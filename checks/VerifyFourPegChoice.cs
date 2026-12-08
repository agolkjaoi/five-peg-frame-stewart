using System;
using System.Collections.Generic;
using System.Linq;

// Four-peg Hanoi. Disk numbers start at 0; peg 0 is the target.
// Build with csc /optimize+ /platform:x64 VerifyFourPegChoice.cs
// Run VerifyFourPegChoice.exe 19 to test 1 through 19 disks.
// Add --min-visitors to test the smallest attainable visitor count at each start.
public class VerifyFourPegChoice
{
    const int smallCount = 3, middleCount = 5, middleStates = 1 << (2 * middleCount), lowStateMask = (1 << (2 * (smallCount + middleCount))) - 1;
    const int chunkBits = 20, chunk = 1 << chunkBits, cmask = chunk - 1;
    int diskCount, smallDiskTotal, upperCount, highCount, tileCount, seedOffset, lowStateCount = 1 << (2 * (smallCount + middleCount));
    ushort[] previousDistances, startDistances;
    struct Move
    {
        public int next, from, to, d;
        public Move(int v, int a, int b, int i)
        {
            next = v;
            from = a;
            to = b;
            d = i;
        }
    }

    static List<Move> Moves(int s, int count)
    {
        int[] top =
        {
            count,
            count,
            count,
            count
        };
        int z = s;
        for (int j = 0; j < count; j++, z >>= 2)
        {
            int p = z & 3;
            if (top[p] == count)
                top[p] = j;
        }

        var list = new List<Move>(6);
        for (int a = 0; a < 4; a++)
            for (int b = 0; b < 4; b++)
                if (top[a] < top[b])
                    list.Add(new Move(s + ((b - a) << (2 * top[a])), a, b, top[a]));
        return list;
    }

    static int Flip(int s, int count, int f)
    {
        int mask = ((1 << (2 * count)) - 1) / 3;
        return s ^ (((((f & 1) != 0 ? ~s : 0) | ((f & 2) != 0 ? s : 0)) & mask) << 1);
    }

    static int Free(int s, int n)
    {
        int r = 15;
        for (int j = 0; j < n; j++, s >>= 2)
            r &= ~(1 << (s & 3));
        return r;
    }

    // The two swaps (0,2) and (1,3) preserve the set and weights of the gates.
    // Store representatives of the upper disk configurations under these swaps.
    int[] orbitIndex, orbitSwap, representatives;
    int[, ] midFlip = new int[4, middleStates];
    Move[][] middleMoves = new Move[middleStates][], upperMoves;
    int[] midFree = new int[middleStates];
    ulong[, ] lowAllow = new ulong[4, 4];
    ulong[][] permute = new ulong[4][];
    ushort[] expand2 = new ushort[65536];
    ulong[, ] gatePair = new ulong[4, 4];
    int[, ] lowPerm = new int[4, 64];
    Move[][] smallMoves = new Move[64][];
    ulong[][] residueLow, residueHigh, pending;
    int[] frontIds = new int[1024], nextIds = new int[1024];
    ulong[] frontMasks = new ulong[1024];
    int queueEnd, layer;
    Dictionary<int, ulong>[] seeds;
    Dictionary<long, int> gate = new Dictionary<long, int>();
    long[] rawStart;
    int[] watchTile, watchBit;
    static ulong[][] AllocateBanks(int sz)
    {
        int n = (sz + chunk - 1) / chunk;
        var a = new ulong[n][];
        for (int j = 0; j < n; j++)
            a[j] = new ulong[Math.Min(chunk, sz - j * chunk)];
        return a;
    }

    int TileOf(long raw, out int bit)
    {
        int lo = (int)(raw & lowStateMask), h = (int)(raw / lowStateCount), p = orbitSwap[h];
        int l = Flip(lo, smallCount + middleCount, p);
        bit = l & 63;
        return orbitIndex[h] * middleStates + (l >> 6);
    }

    long Encode(int mask, bool endpoint)
    {
        long raw = 0;
        for (int i = 0; i < smallDiskTotal; i++)
            raw |= (long)((mask >> i & 1) != 0 ? (endpoint ? 1 : 2) : (endpoint ? 3 : 1)) << (2 * i);
        return raw;
    }

    int DistanceCode(int id, int bit)
    {
        ulong mask = 1UL << bit;
        int k = id >> chunkBits, j = id & cmask;
        return ((residueLow[k][j] & mask) != 0 ? 1 : 0) + ((residueHigh[k][j] & mask) != 0 ? 2 : 0);
    }

    void Offer(int id, ulong bits)
    {
        if (bits == 0)
            return;
        int k = id >> chunkBits, j = id & cmask;
        bits &= ~(residueLow[k][j] | residueHigh[k][j]);
        if (bits == 0)
            return;
        var buf = pending[k];
        if (buf[j] == 0)
        {
            if (queueEnd == nextIds.Length)
                Array.Resize(ref nextIds, 2 * queueEnd);
            nextIds[queueEnd++] = id;
        }

        buf[j] |= bits;
    }

    // Each bit is one of the 64 placements of the three smallest disks. The
    // table expands moves of disks 0 and 1; shifts add legal moves of disk 2.
    ulong Expand(ulong v)
    {
        ulong z = (ulong)expand2[(int)(v & 65535)] | ((ulong)expand2[(int)(v >> 16 & 65535)] << 16) | ((ulong)expand2[(int)(v >> 32 & 65535)] << 32) | ((ulong)expand2[(int)(v >> 48)] << 48);
        for (int a = 0; a < 4; a++)
            for (int b = a + 1; b < 4; b++)
            {
                int shift = 16 * (b - a);
                z |= ((v & gatePair[a, b]) << shift) | ((v & gatePair[b, a]) >> shift);
            }

        return z;
    }

    ulong Permute(ulong v, int p)
    {
        if (p == 0)
            return v;
        ulong r = 0;
        var lut = permute[p];
        for (int j = 0; j < 8; j++, v >>= 8)
            r |= lut[(j << 8) + (int)(v & 255)];
        return r;
    }

    void Initialize()
    {
        upperCount = smallDiskTotal - smallCount - middleCount;
        int hs = 1 << (2 * upperCount);
        orbitIndex = new int[hs];
        orbitSwap = new int[hs];
        var reps = new List<int>();
        for (int i = 0; i < hs; i++)
        {
            int r = i;
            for (int j = 1; j < 4; j++)
            {
                int w = Flip(i, upperCount, j);
                if (w < r)
                {
                    r = w;
                    orbitSwap[i] = j;
                }
            }

            if (r == i)
            {
                orbitIndex[i] = reps.Count;
                reps.Add(i);
            }
            else
                orbitIndex[i] = orbitIndex[r];
        }

        representatives = reps.ToArray();
        highCount = representatives.Length;
        tileCount = checked(highCount * middleStates);
        upperMoves = new Move[highCount][];
        for (int h = 0; h < highCount; h++)
        {
            var list = new List<Move>();
            foreach (var u in Moves(representatives[h], upperCount))
            {
                int i = orbitIndex[u.next];
                for (int p = 0; p < 4; p++)
                    if (Flip(u.next, upperCount, p) == representatives[i])
                        list.Add(new Move(i * middleStates, u.from, u.to, p));
            }

            upperMoves[h] = list.ToArray();
        }

        for (int i = 0; i < middleStates; i++)
        {
            middleMoves[i] = Moves(i, middleCount).ToArray();
            midFree[i] = Free(i, middleCount);
            for (int p = 0; p < 4; p++)
                midFlip[p, i] = Flip(i, middleCount, p);
        }

        for (int i = 0; i < 64; i++)
        {
            smallMoves[i] = Moves(i, smallCount).ToArray();
            int mask = Free(i, smallCount);
            for (int a = 0; a < 4; a++)
                for (int b = 0; b < 4; b++)
                    if ((mask & (1 << a | 1 << b)) == (1 << a | 1 << b))
                        lowAllow[a, b] |= 1UL << i;
            for (int p = 0; p < 4; p++)
                lowPerm[p, i] = Flip(i, smallCount, p);
            foreach (var u in smallMoves[i])
                if (u.d == 2)
                    gatePair[u.from, u.to] |= 1UL << i;
        }

        for (int i = 0; i < 16; i++)
        {
            int z = 1 << i;
            foreach (var u in Moves(i, 2))
                z |= 1 << u.next;
            for (int k = 1 << i; k < 65536; k += (2 << i))
                for (int j = k; j < k + (1 << i); j++)
                    expand2[j] |= (ushort)z;
        }

        for (int p = 1; p < 4; p++)
        {
            var lut = permute[p] = new ulong[2048];
            for (int j = 0; j < 64; j++)
                for (int b = 0; b < 256; b++)
                    if ((b >> (j % 8) & 1) != 0)
                        lut[(j / 8 << 8) + b] |= 1UL << lowPerm[p, j];
        }

        seeds = new Dictionary<int, ulong>[previousDistances.Max(x => (int)x) + 2];
        seedOffset = previousDistances.Min(x => (int)x) + 1;
        rawStart = new long[1 << smallDiskTotal];
        watchTile = new int[1 << smallDiskTotal];
        watchBit = new int[1 << smallDiskTotal];
        for (int e = 0; e < previousDistances.Length; e++)
        {
            int bit;
            long raw = Encode(e, true);
            int tile = TileOf(raw, out bit), w = previousDistances[e] + 1;
            var row = seeds[w] ?? (seeds[w] = new Dictionary<int, ulong>());
            ulong val;
            row.TryGetValue(tile, out val);
            row[tile] = val | (1UL << bit);
            gate[raw] = w;
            raw = rawStart[e] = Encode(e, false);
            watchTile[e] = TileOf(raw, out watchBit[e]);
        }

        residueLow = AllocateBanks(tileCount);
        residueHigh = AllocateBanks(tileCount);
        pending = AllocateBanks(tileCount);
        startDistances = new ushort[2 << smallDiskTotal];
    }

    // Weighted BFS. Seed the configurations in which the largest disk can move
    // on the layer 1 + their exact small-disk distance to the corner.
    void Search()
    {
        int count = 0;
        for (layer = seedOffset;; layer++)
        {
            queueEnd = 0;
            for (int j = 0; j < count; j++)
            {
                int tile = frontIds[j], l = tile & (middleStates - 1), h = tile / middleStates;
                ulong bits = frontMasks[j];
                Offer(tile, Expand(bits));
                foreach (var u in middleMoves[l])
                    Offer(h * middleStates + u.next, bits & lowAllow[u.from, u.to]);
                int free = midFree[l];
                if ((free & (free - 1)) != 0)
                    foreach (var u in upperMoves[h])
                    {
                        int want = 1 << u.from | 1 << u.to;
                        if ((free & want) != want)
                            continue;
                        ulong send = bits & lowAllow[u.from, u.to];
                        if (send != 0)
                            Offer(u.next + midFlip[u.d, l], Permute(send, u.d));
                    }
            }

            if (layer < seeds.Length && seeds[layer] != null)
                foreach (var kv in seeds[layer])
                    Offer(kv.Key, kv.Value);
            // Zero is reserved for unseen. The three other codes are distance residues.
            int color = (layer - seedOffset) % 3 + 1;
            if (frontMasks.Length < queueEnd)
                Array.Resize(ref frontMasks, nextIds.Length);
            for (int j = 0; j < queueEnd; j++)
            {
                int i = nextIds[j], k = i >> chunkBits, u = i & cmask;
                ulong bits = pending[k][u];
                pending[k][u] = 0;
                if ((color & 1) != 0)
                    residueLow[k][u] |= bits;
                if ((color & 2) != 0)
                    residueHigh[k][u] |= bits;
                frontMasks[j] = bits;
            }

            for (int e = 0; e < previousDistances.Length; e++)
                if (startDistances[e | (1 << smallDiskTotal)] == 0 && DistanceCode(watchTile[e], watchBit[e]) != 0)
                    startDistances[e | (1 << smallDiskTotal)] = startDistances[(previousDistances.Length - 1) ^ e] = (ushort)layer;
            var tmp = frontIds;
            frontIds = nextIds;
            nextIds = tmp;
            count = queueEnd;
            if (count == 0 && layer >= seeds.Length - 1)
                break;
            if (layer % 50 == 0)
                Console.WriteLine("N={0} layer={1} active tiles={2}", diskCount, layer, count);
        }

        if (startDistances.Any(x => x == 0))
            throw new Exception("missed starts");
        pending = null;
        frontIds = nextIds = null;
        frontMasks = null;
        GC.Collect();
    }

    static int Pop(int x)
    {
        int n = 0;
        while (x != 0)
        {
            x &= x - 1;
            n++;
        }

        return n;
    }

    bool[] allowedVisitorCounts;
    int original;
    int maximumVisitors = int.MaxValue;
    Dictionary<int, HashSet<long>> rejected;
    HashSet<int> histories = new HashSet<int>();
    // Adjacent distances differ by at most 1, so residues modulo 3 identify
    // every strictly descending edge. Stop at a gate only when it is optimal.
    bool FindWitness(long r, int seen, int depth)
    {
        if (maximumVisitors != int.MaxValue && Pop(seen) > maximumVisitors)
            return false;
        int cost;
        if (gate.TryGetValue(r, out cost) && cost == depth)
        {
            int k = Pop(seen);
            histories.Add(k);
            if (allowedVisitorCounts[k])
                return true;
        }

        HashSet<long> tab;
        if (rejected.TryGetValue(seen, out tab) && tab.Contains(r))
            return false;
        int want = ((depth - 1 - seedOffset) % 3 + 3) % 3 + 1, lo = (int)(r & lowStateMask), h = (int)(r / lowStateCount), q = lo >> 6, b = lo & 63;
        foreach (var v in smallMoves[b])
        {
            long t = r - b + v.next;
            if (TryMove(t, v.to, v.d, seen, depth, want))
                return true;
        }

        int f = Free(b, smallCount);
        if ((f & (f - 1)) != 0)
        {
            foreach (var v in middleMoves[q])
            {
                int pins = 1 << v.from | 1 << v.to;
                if ((pins & f) == pins && TryMove(r + 64L * (v.next - q), v.to, v.d + smallCount, seen, depth, want))
                    return true;
            }

            f &= midFree[q];
            if ((f & (f - 1)) != 0)
                foreach (var v in Moves(h, upperCount))
                {
                    int pins = 1 << v.from | 1 << v.to;
                    if ((pins & f) == pins && TryMove(r + (long)lowStateCount * (v.next - h), v.to, v.d + smallCount + middleCount, seen, depth, want))
                        return true;
                }
        }

        if (!rejected.TryGetValue(seen, out tab))
            rejected.Add(seen, tab = new HashSet<long>());
        tab.Add(r);
        return false;
    }

    bool TryMove(long t, int to, int disk, int seen, int depth, int want)
    {
        int bit;
        int tile = TileOf(t, out bit);
        return depth > seedOffset && DistanceCode(tile, bit) == want && FindWitness(t, seen | (to == 1 ? (1 << disk) & original : 0), depth - 1);
    }

    // For each original configuration seek an optimal path with an admissible
    // visitor count. If all feasible counts satisfy the inequality, skip DFS.
    // After filtering with a necessary move bound, try successive runs of
    // good or bad counts from low to high. The first attainable run gives
    // the sign of the minimum. The final run is attainable by exhaustion.
    bool MinimumVisitorsGood(long start, int distance, bool[] good, int count)
    {
        int[] possible = Enumerable.Range(0, count)
            .Where(k => (1 << (count - k - 1)) + k <= distance - seedOffset + 1).ToArray();
        if (possible.Length == 0)
            throw new Exception("Move bound excluded every optimal path");
        for (int i = 0; i < possible.Length;)
        {
            bool sign = good[possible[i]];
            allowedVisitorCounts = new bool[count];
            do {
                maximumVisitors = possible[i++];
                allowedVisitorCounts[maximumVisitors] = true;
            } while (i < possible.Length && good[possible[i]] == sign);
            if (i == possible.Length)
                return sign;
            rejected = new Dictionary<int, HashSet<long>>();
            histories.Clear();
            if (FindWitness(start, 0, distance))
                return sign;
        }
        throw new Exception("Unreachable");
    }

    void CheckInitialStates(bool minimumVisitors)
    {
        int bad = 0, screen = 0;
        int all = (2 << smallDiskTotal) - 1;
        var cache = new Dictionary<int, List<int[]>>();
        for (int e = 1 << smallDiskTotal; e <= all; e++)
        {
            int r = Pop(e), d = startDistances[e];
            List<int[]> rows;
            if (!cache.TryGetValue(r, out rows))
            {
                rows = new List<int[]>();
                cache[r] = rows;
                for (int k = 0; k < r; k++)
                {
                    int largestDiskMask = (all + 1) - (1 << (diskCount - r + k));
                    var row = new int[k + 1];
                    for (int t = 0; t <= k; t++)
                        row[t] = startDistances[largestDiskMask | ((1 << t) - 1)];
                    rows.Add(row);
                }
            }

            allowedVisitorCounts = rows.Select(x => x.Min() <= d).ToArray();
            bool need = false;
            // Non-visitors other than the largest have to make a three-peg
            // transfer before it moves. Every suffix costs at least seedOffset-1.
            for (int k = 0; k < r; k++)
                if (!allowedVisitorCounts[k] && (1 << (r - k - 1)) <= d - seedOffset + 1)
                    need = true;
            if (!need)
                continue;
            screen++;
            original = e;
            if (minimumVisitors)
            {
                if (!MinimumVisitorsGood(rawStart[e & ((1 << smallDiskTotal) - 1)], d, allowedVisitorCounts, r))
                {
                    Console.WriteLine("Minimum visitor count fails at N={0}, mask={1}, distance={2}", diskCount, e, d);
                    if (++bad >= 4)
                        break;
                }
                continue;
            }
            rejected = new Dictionary<int, HashSet<long>>();
            histories.Clear();
            if (!FindWitness(rawStart[e & ((1 << smallDiskTotal) - 1)], 0, d))
            {
                Console.WriteLine("COUNTER n={0} e={1} d={2} ks={3}", diskCount, e, d, string.Join(",", histories));
                foreach (int k in histories)
                    Console.WriteLine(" k={0} candidates={1}", k, string.Join(",", rows[k]));
                if (++bad >= 4)
                    break;
            }
        }

        Console.WriteLine("scan n={0} screened={1} failures={2}", diskCount, screen, bad);
    }

    // Up to eight disks, also check the claim directly in the full Hanoi graph.
    static ushort[] InitialCornerTable(int disks, bool minimumVisitors)
    {
        int configurations = 1 << (2 * disks);
        int[] queue = new int[configurations];
        int[] distance = Enumerable.Repeat(-1, configurations).ToArray();
        distance[0] = 0;
        int queueEnd = 1;
        for (int head = 0; head < queueEnd; head++)
        {
            int state = queue[head];
            foreach (Move move in Moves(state, disks))
            {
                if (distance[move.next] >= 0)
                    continue;
                distance[move.next] = distance[state] + 1;
                queue[queueEnd++] = move.next;
            }
        }

        ushort[] result = new ushort[1 << disks];
        for (int e = 0; e < result.Length; e++)
        {
            int state = 0;
            for (int j = 0; j < disks; j++)
                state |= ((e >> j & 1) != 0 ? 2 : 1) << (2 * j);
            result[e] = (ushort)distance[state];
        }

        var labels = Enumerable.Range(0, disks).ToArray();
        for (int e = 1 << (disks - 1); e < result.Length; e++)
        {
            int initial = labels.Sum(i => (((e >> i & 1) != 0) ? 2 : 1) << (2 * i));
            int minCount = disks;
            bool minGood = false;
            var visited = new HashSet<long>();
            Func<int, int, bool> hasWitness = null;
            hasWitness = (state, visitors) =>
            {
                if (minimumVisitors && (Pop(visitors) >= minCount || !visited.Add(((long)state << disks) | (uint)visitors)))
                    return false;
                foreach (Move move in Moves(state, disks))
                {
                    if (distance[move.next] + 1 != distance[state])
                        continue;
                    if (move.d == disks - 1)
                    {
                        if (move.from != 2 || move.to != 0)
                            throw new Exception("Indirect largest-disk move");
                        int k = Pop(visitors), h = Pop(e) - k;
                        int high = (1 << disks) - (1 << (disks - h));
                        bool good = false;
                        for (int t = 0; t <= k; t++)
                            if (result[high | ((1 << t) - 1)] <= result[e])
                                good = true;
                        if (!minimumVisitors && good)
                            return true;
                        if (k < minCount)
                        {
                            minCount = k;
                            minGood = good;
                        }
                    }
                    else
                    {
                        int visit = move.to == 1 ? e & (1 << move.d) : 0;
                        if (hasWitness(move.next, visitors | visit))
                            return true;
                    }
                }
                return false;
            };
            bool found = hasWitness(initial, 0);
            if (!(minimumVisitors ? minGood : found))
                throw new Exception("Counterexample at N=" + disks + ", mask=" + e);
        }
        return result;
    }

    void CheckFixedPathExample()
    {
        const int largest = 1 << 11;
        original = largest | (1 << 1);
        int distance = startDistances[original];
        for (int k = 0; k <= 1; k++)
        {
            allowedVisitorCounts = new bool[2];
            allowedVisitorCounts[k] = true;
            histories.Clear();
            rejected = new Dictionary<int, HashSet<long>>();
            if (!FindWitness(rawStart[1 << 1], 0, distance))
                throw new Exception("Missing optimal visitor count at 12 disks");
        }
        int empty = startDistances[largest], withZero = startDistances[largest | 1];
        int otherFamily = startDistances[largest | (1 << 10)];
        Console.WriteLine("12 disks, E={1,11}: D(E)=" + distance +
            ", visitor family=" + empty + "," + withZero +
            ", non-visitor family=" + otherFamily);
        if (distance != 64 || empty != 66 || withZero != 65 || otherFamily != 52)
            throw new Exception("Unexpected 12-disk distances");
    }

    static ushort[] Next(ushort[] previous, int n, bool minimumVisitors)
    {
        var run = new VerifyFourPegChoice();
        run.previousDistances = previous;
        run.diskCount = n;
        run.smallDiskTotal = n - 1;
        run.Initialize();
        run.Search();
        if (n == 12)
            run.CheckFixedPathExample();
        run.CheckInitialStates(minimumVisitors);
        return run.startDistances;
    }

    public static void Main(string[] args)
    {
        int last = args.Length == 0 ? 14 : int.Parse(args[0]);
        if (last < 1 || last > 19)
            throw new ArgumentOutOfRangeException("last", "Use 1 through 19.");
        bool minimumVisitors = args.Skip(1).Contains("--min-visitors");
        ushort[] previous = null;
        for (int n = 1; n <= Math.Min(last, 8); n++)
            previous = InitialCornerTable(n, minimumVisitors);
        for (int n = 9; n <= last; n++)
        {
            previous = Next(previous, n, minimumVisitors);
            GC.Collect();
        }
    }
}
