# Two entropy rays that no weighted tree realizes

Jad Nasser

[Full manuscript](paper/main.pdf) · [Original question](https://arxiv.org/abs/2412.15364) · [Build instructions](README.md#reproduce-the-proof)

A weighted tree assigns an entropy to a set of boundary labels by the minimum cost of cutting it away from the other labels. Neither ray below can be realized by a finite tree with nonnegative edge weights, even if a label can appear on several vertices.

## Ray 207

For the equal-weight ring with one terminal per label, a six-label tree realization exists. The proof shows that every ring from seven labels onward has a cut profile incompatible with a tree. At seven labels, counting the purifier, this rules out catalogue ray 207. [Ring theorem and ray 207](lean-ring/RingObstruction.lean)

## Ray 111

Merge two of the boundary parties. Applying five-party entropy inequalities to the merged data rules out a weighted-tree realization of the original six-party ray, including arbitrary positive rescalings. [Ray 111 theorem](lean-111/Ray111.lean)

## Lean statements

- [Ray111.no_tree_ray111](lean-111/Ray111.lean)
- [RingObs.no_tree_ring and RingObs.no_tree_ray207](lean-ring/RingObstruction.lean)
