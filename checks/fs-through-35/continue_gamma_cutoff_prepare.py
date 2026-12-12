from pathlib import Path
import argparse
import json

parser = argparse.ArgumentParser(description='Reproduce the local cutoff improvement at repository commit bfa3cfd85d85e7ba447dd559857dd95277a021f9.')
parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parent / 'five-peg-frame-stewart')
parser.add_argument('--out', type=Path, default=Path(__file__).resolve().parent)
args = parser.parse_args()
root = args.out.resolve()
root.mkdir(parents=True, exist_ok=True)
repo = args.repo.resolve()
source = (repo / 'checks/verify-five-peg-cutoff.cjs').read_text()
assert source.count('const start=Number(process.argv[2]??52)') == 1, 'Unexpected source version'
prefix = source.split('const start=Number(process.argv[2]??52)')[0]
prefix = prefix.replace('require("./hanoi-gather-costs.cjs")',
    'require(' + json.dumps(str(repo / 'checks/hanoi-gather-costs.cjs')) + ')')
driver = r'''
const start=51,end=51;
for(let L=1;L<=52;L++) extendEssential(L);
const points=[];
for(const size of [23425,23426,23445,23446,23449,23450,23472,23476]) {
  const L=level(size);
  points.push({size,L,coarse:essentialAtSize(size,pow(L)/16n),
    fine:essentialAtSize(size,pow(L)/1024n)});
}
const result={mode:MODE,essential,essentialSamples,points};
console.log(JSON.stringify(result,(_,v)=>typeof v==='bigint'?v.toString():v));
if(process.argv.includes('--endpoint')) {
  console.log('ENDPOINT_23658',!!largeDeficit(51,23657));
  console.log('ENDPOINT_23659',!!largeDeficit(51,23658));
}
if(process.argv.includes('--level52')) {
  const cert=largeDeficit(52);
  console.log('LEVEL52',!!cert,cert&&terminal(52,cert));
}
'''
for mode in ('base','n','two','new'):
    body=prefix
    if mode!='base':
        baseline={
            'n':'BigInt(n)',
            'two':'max(BigInt(n),2n*BigInt(n)-10n)',
            'new':'max(BigInt(n),max(2n*BigInt(n)-10n,4n*BigInt(n)-50n))',
        }[mode]
        body=body.replace('const essential = [0n];',
            f'const basicEssential = n => {baseline};\nconst essential = [0n];')
        body=body.replace('const initial = max(BigInt(tetra(L)),grosu);',
            'const initial = max(basicEssential(tetra(L)),grosu);')
        body=body.replace('const lower=samples.at(-1).g;',
            'const lower=max(samples.at(-1).g,basicEssential(t));')
        body=body.replace('const L=level(size);\n  const mult=',
            'const L=level(size);\n  const baseline=max(essential[L],basicEssential(size));\n  const mult=')
        body=body.replace('return D<essential[L] || essentialContradiction(L,D,size);',
            'return D<baseline || essentialContradiction(L,D,size);')
        body=body.replace('return max(essential[L],BigInt(mult)*unit+1n);',
            'return max(baseline,BigInt(mult)*unit+1n);')
    (root/f'continue_gamma_cutoff_{mode}.cjs').write_text(body+driver.replace('MODE',repr(mode)))
    if mode == 'new':
        search_driver = r'''
const start=51,end=51;
for(let L=1;L<=52;L++) extendEssential(L);
for(let cutoff=23657;cutoff>=23635;cutoff--) {
 const good=!!largeDeficit(51,cutoff);
 console.log(JSON.stringify({cutoff,good}));
 if(!good)break;
}
'''
        (root/'continue_gamma_cutoff_search.cjs').write_text(body+search_driver)
print('Generated comparison scripts in ' + str(root))
