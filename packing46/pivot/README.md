# Checking the residual case by a larger enumeration

The main argument in [Pivot.md](../btheory/Pivot.md) forces a suitable point by a small calculation modulo 17. Here is another route for the full upper bound, avoiding the classification of signed matrices or the equality of triangle counts.

Once Cases A and B have been excluded, every vertex in each leave lies in a triangle. Otherwise the three neighbors of a vertex outside triangles are pairwise nonadjacent, which gives A or B. This applies in the dual because interchanging points with lines preserves the parameters and linearity. Two overlapping triangles form an isolated $K_4$ by the cut bound. The line leave must have a $K_4$, since 46 is not divisible by three. As in the main proof, four disjoint lines give a closed set of 28 points, with 18 points outside. Both sets consist of whole components of the point leave.

On each side remove the $k$ isolated $K_4$ components. The remaining $3n$ vertices split into disjoint triangles. Contract these to get a loopless cubic multigraph. An edge of multiplicity two would make a cut of size two around the joined pair and is forbidden. A triple edge forms an entire component and is allowed. The equations $4k+3n=28$ or $18$ imply $n$ is even and at most eight. No connectivity assumption is needed.

The program `pivot.py` visits every labeled graph of that kind. At vertex $i$, choose any set of the required number of later neighbors with remaining capacity. When all three edges remain, also try a triple edge to each later vertex with all three still available. The choices exactly describe the upper triangle of the adjacency matrix $H$ with edge multiplicities. On each side the determinant contribution is
$$
(3\cdot7^3)^k 48^{n/2} \det(27I-H)
$$
by the matching calculation in the main argument, with empty determinant 1. For contributions $u,v$, the determinant condition requires $3uv$ to be an integer square because $3uv=(3\det N/7)^2$ and a rational square root of an integer is integral. All 65 pairs of distinct contribution values fail. The script uses only Python integers, exact divisions with remainder checks and integer square roots. Run `python3 pivot/pivot.py` from the package root.
