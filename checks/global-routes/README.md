# Global approaches to five-peg Frame–Stewart

[日本語の概要と再現手順](five_peg_global_README.md) · [Main manuscript in Japanese](five_peg_global_routes_ja.md) · [Current finite results](../../docs/en/through-35.md)

The files listed in [MANIFEST.json](MANIFEST.json) preserve the December 12 research bundle. Its closing reference to an earlier 37-disk result has no accompanying lower-bound proof here. The separate certificate establishes optimality through 35. The 36-disk witness in this directory moves every disk at least once with free endpoints in 98 moves.

## What the evidence establishes

* **One destination suffices.** If every disk that visits a destination peg finishes there, those disks transfer as a tower and the rest evacuate using four pegs. Their ranks can be interleaved. Proving that some shortest evacuation has such a peg at every size would be equivalent to the five-peg conjecture given four-peg optimality. A directed cycle among the three destinations describes the obstruction when every destination has an outgoing edge. [Projection and exchange arguments](conceptual_parking_global_memo.md)
* **Peak occupancy loses timing information.** The 22-disk evacuation takes 188 moves while a proposed bound based on the maximum height on one peg demands 193. Different disks can reuse the peg. The example concerns arbitrary legal evacuations and leaves the shortest-path version open. [Move sequence](conceptual_parking_capacity_counter_L5.json)
* **The next essential-path bound needs more information.** The 36-disk example has ten disks moving once, ten twice, fourteen four times and two six times. All six-move disks count towards the proposed bound of 35 disks moving at most seven times, which the example refutes. The weighted quantity $8n-L$ equals 190 here, exactly the conjectured maximum. The obstruction for potentials applies to finite collections of monotone, saturating statistics of proper peg projections on arbitrary words. [Edge-word model and limitations](conceptual_audit_memo.md) · [Witness](next_sat_cap6_36_witness.json)
* **Six fixed block strategies.** For each of the six specified templates using internal FS transfers, exact rational certificates give cost at least $F_5(N)+2$ for every feasible choice of positive block sizes. Other templates and paths with a variable number of blocks remain open. [Proof and coefficient tables](conceptual_exchange_block_theorem.md)

## Reproduce the main checks

Run these commands in a working copy of this directory with Python 3. The last two scripts write JSON results locally.

~~~sh
python conceptual_exchange_block_verify.py
python conceptual_exchange_certificates.py --exact
python conceptual_parking_capacity_counter.py 5
python conceptual_audit_word_model.py
~~~

The outputs match the [six arithmetic certificates](conceptual_exchange_block_verified.jsonl), [weighted distances and counterexamples](conceptual_exchange_certificates.log), [188-move replay](conceptual_parking_capacity_counter_L5.json) and [36 disk layers and ten one-move cuts](conceptual_audit_word_model.json).
