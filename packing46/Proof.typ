#set document(title: "The 46-point packing problem | A computer-assisted proof for review", author: "Jason Odom, project director • ChatGPT, mathematics and formalization")
#let ink = rgb("153044")
#let sea = rgb("096C63")
#let rule = rgb("BECFCE")
#let muted = rgb("496174")
#let sans = "Lato"
#set page(paper: "us-letter", margin: (left: 51pt, right: 51pt, top: 61pt, bottom: 56pt),
  header: block(width: 100%)[
    #set text(font: sans, size: 8.1pt, fill: sea, weight: 700, tracking: .65pt)
    FINITE GEOMETRY  /  46 POINTS #h(1fr) PROOF DRAFT  ·  14 DEC 2026
    #v(4pt)
    #line(length:100%,stroke:.7pt+rule)
  ],
  footer: block(width:100%)[
    #line(length:100%,stroke:.6pt+rule)
    #v(3pt)
    #set text(font:sans,size:8.5pt,fill:muted)
    Jason Odom  /  Jasonodomjr2 #h(1fr) Computer-assisted proof for review #h(1fr) #context counter(page).display("1 / 1",both:true)
  ])
#set text(font:"Libertinus Serif", size:11.95pt, fill:ink)
#set par(leading:.59em,spacing:.79em)
#show link: it => text(fill:sea, it)
#let head(x) = block(above:0pt, below:15pt)[#text(font:sans,size:21.7pt,weight:700,fill:ink)[#x]]
#let sub(x) = block(above:15pt,below:5pt)[#text(font:sans,size:12.3pt,weight:700,fill:sea)[#x]]
#let call(x) = block(width:100%,fill:rgb("EFF6F4"),stroke:(left:2.3pt+sea),inset:11pt,above:9pt,below:12pt)[#x]
#let small(x) = text(size:9.8pt,fill:muted)[#x]
#let thead(..x) = table.header(..x.pos().map(t => table.cell(fill:ink, text(font:sans,fill:white,size:9.2pt,weight:700,t))))
#set table(inset:(x:7pt,y:6pt), stroke:none,fill:(x,y) => if calc.odd(y) {rgb("F0F4F5")})
#let github = "https://github.com/Jasonodomjr2/opengoat-research/tree/11ec224408d9f149726f70bc93be0989c5f83dd3/configuration-cuts"
#let brouwer = "https://aeb.win.tue.nl/codes/Andw.html"
#let gropp = "https://conferences.famnit.upr.si/event/4/attachments/14/88/Gropp.pdf"
#head[Seven-point packings on 46 points]
#text(font:sans,fill:sea,size:11pt,weight:700)[A computer-assisted nonexistence argument for a symmetric $46_7$ configuration]
#v(4pt)
Choose seven-element subsets of a 46-element set. Call them lines. No pair of points may lie on two lines. How many lines can we choose?

#call[*Proposed theorem.* The maximum is 45. Equivalently, $A(46,12,7)=45$. This draft gives a finite computer-assisted proof for review. Its exhaustive searches run outside Lean. External review and a complete formalization remain outstanding.]

Two weight-seven binary words whose supports meet in $s$ positions have Hamming distance $14-2s$. The distance condition is therefore exactly $s <= 1$. Brouwer’s #link(brouwer)[constant-weight code table] lists bounds of 45 and 46 and credits Baker’s elliptic semiplane on 45 points. Adding an unused point preserves the 45 lines. Page 7 gives explicit data.

#sub[1   What equality would force]
Every occurrence of a point uses six new partners. There are 45 possible partners, so a point can lie on at most seven lines. Counting incidences now bounds the number of lines by 46. Suppose there are 46. The average degree is seven, so every point attains that bound and misses exactly three points. Each line meets exactly 42 others, six at each point, and misses three. The dual structure, interchanging points and lines, has the same properties.

#sub[2   The two searches]
Pages 2–3 prove the existence of a point $p$ whose three missed points $T$ have all three pairs covered. Call $p$ the pivot and the members of $T$ the tags. If any two of the pair lines coincide, all three coincide by uniqueness. This leaves exactly two cases.
#block(text(size:10.5pt)[
#table(columns:(.63fr,2.52fr,1.05fr,1fr,.82fr),align:(left,left,right,right,right),thead([Case],[How the tags occur],[Central arrays¹],[Survivors²],[Extend]),
[A],[One line through all three],[21,601],[81],[0],
[B],[Three distinct pair lines],[52,666],[6],[0])
])
#small[¹ Representatives under the relabelings on pages 4–5. ² Partial arrangements left after filling the lines containing no tags and avoiding the pivot. Some arrangements can be equivalent under additional relabelings.]

#sub[3   Why the last step is small]
A point requiring a new line needs six fresh partners. In each Case B survivor we find a point whose remaining candidates are covered by five existing lines, so at most five partners can be chosen. Case A has a related obstruction. The archive supplies the enumeration code, the 87 surviving inputs and local certificates. The main burden of review is the completeness of the reductions and searches.
#v(1fr)
#small[*Project attribution.* Jason Odom (Jasonodomjr2) directed the research. OpenAI’s ChatGPT produced the mathematical argument, implementations, Lean proofs and text. The calculations were cross-checked within this project. No priority claim is made.]
#pagebreak()
#head[Why a suitable pivot must exist]
#sub[4   A lower bound on cuts]
Let $N$ be the point-by-line incidence matrix. Let $A$ join points never on a line together and $B$ join disjoint lines. Both graphs, called leaves, are cubic. Use the same letters for their adjacency matrices. With $J$ the all-ones matrix,
$ N N^top = 6I+J-A, quad N^top N = 6I+J-B, quad A N=N B. $
The last identity follows by associativity since $N J = J N=7J$. Define $L=3I-A$ and $M=3I-B$. For a cut of $A$, let $D$ be the crossing edges, $d=abs(D)$, and $a_i$ the number of crossing edges incident to vertex $i$. Take an indicator $u$ of one shore, $e=L u$, $w=N^top u$. The entries of $e$ are $a_i$ on that shore and $-a_i$ on the other. Each shore has absolute weight $d$. Then $M w=N^top e$, $J e=0$, and
$ w^top M w = u^top (3I+J+L) L u = 3d + sum_(i j in D)(a_i+a_j). $
Here $u^top L u=d$ counts crossing edges, and $e^top e=sum_i a_i^2$ counts each endpoint weight once for every incident crossing edge. By integrality of $w$ and the triangle inequality, summing over unordered edges,
$ 1/2 norm(N^top e)_1 <= sum_(i j in E(B)) abs(w_i-w_j) <= sum_(i j in E(B))(w_i-w_j)^2 = w^top M w. $
For a line, let $r,s$ be its sums of weights $a_i$ on the two shores. The contribution to the norm is $r+s-2 min(r,s)$. We have $min(r,s)<=r s$. Over all lines, $r+s$ sums to $14d$. The products count all opposite-shore pairs with weights except the crossing edges. Thus
$ 1/2 norm(N^top e)_1 >= 7d-d^2+sum_(i j in D)a_i a_j. $
Combining bounds gives $d(d-3)>=sum_(i j in D)(a_i-1)(a_j-1)>=0$. Every positive cut has size at least three. Transposition gives the same statement for $B$. This is the required specialization of the #link(github)[general cut inequality].

#sub[5   Triangles and components]
A point outside triangles of $A$ is a suitable pivot. No two of its three neighbors are adjacent, so each pair occurs on a line. Suppose all points lie in triangles. Two intersecting triangles in a cubic graph share an edge. Their four vertices have at most two edges to the outside. The cut bound forces them to form an isolated $K_4$. All other triangles partition the remaining points. Each vertex in one has one external edge. Contract these triangles. The result is loopless and cubic. A double edge would give a cut of size two, so parallel edges are possible only as a whole triple-edge component $D_2$, expanding to a six-point prism.

Let $k,k'$ be the counts of isolated $K_4$ components in $A,B$. Since $6I-A$ is positive definite, $N$ is invertible. Hence $A$ and $B$ are similar, with the same triangle count $T_0$ by the trace of their cubes. Counting vertices outside triangles gives
$ 0=46-3T_0+8k, quad 0<=46-3T_0+8k'. $
Consequently $k' >= k >= 1$, since $k equiv 1 mod 3$.
#pagebreak()
#head[A determinant obstruction modulo 17]
#sub[6   Four disjoint lines]
A $K_4$ of $B$ gives four disjoint lines. Their union $U$ of 28 points is closed in $A$. Indeed, at a point on one of the four lines the six other lines through it must meet each of the other three selected lines, since those lines already miss three. They meet in six distinct points on each. Each point thus has one missed partner in each other group. The matchings between groups force every component inside $U$ to have order divisible by four. In particular, no prism of order six is inside.

If two such unions exist, each line of one meets all four of the other. The unions share 16 points. The six points outside both form a prism, being a union of components. Every such union therefore avoids this prism. On the remaining 40 points the complements of these unions are pairwise disjoint sets of 12, so $k'<=3$. This also holds when there is just one union. Hence $k=1$. The point $K_4$ lies inside $U$, as 28 is not divisible by six and all components made by expanding triangles have order divisible by six.

#sub[7   The only small matrices needed]
After removing this $K_4$, contract the eight triangles in $U$ and the six outside to obtain $H_8$ and $H_6$. Each of the four groups inside now has six points. Each triangle uses three groups, so exactly two triangles omit each group. In a triangle missing group $i$, the corner of group $j$ has its external edge to a corner in group $i$ whose triangle misses $j$. Hence $H_8$ is a two-fold cover of $K_4$. The graph $H_6$ is $K_(3,3)$, a prism, $D_2$ with $K_4$, or three $D_2$ components. For the simple cases, take the complement of a six-cycle or two disjoint triangles.

Write $d(H)=det(27I-H)$. In the expansion of $H_t$, let $R$ be the external matching matrix and $C$ the $3t times t$ triangle membership matrix. Since $R^2=I$, $C^top C=3I$ and $C^top R C=H_t$, the determinant lemma gives
$ det(7I-R-C C^top) = 48^(3t/2) det(I-C^top ((7I+R)/48) C)=48^(t/2)d(H_t). $
Adding $J$ to $6I-A$ replaces its eigenvalue 3 on constants with 49. The point $K_4$ contributes $3 dot 7^3$. Splitting the cover into equal and opposite coordinates in each pair gives $d(H_8)=24 dot 28^3 d(S)$, with $S$ a signed $K_4$ adjacency matrix. Thus
$ (det N)^2=49 dot 7^3 dot 48^7 dot 24 dot 28^3 d(S)d(H_6). $
Modulo 17 the constant factor is 15. The four $H_6$ cases above give residues $7,12,6,12$. Direct expansion over the 64 signings gives $d(S)$ residues $1,8,4$. The products with 15 are all nonsquares modulo 17. This contradiction proves the pivot claim. The archive gives both the arithmetic and a second check allowing more component types.

#block(text(size:10.3pt)[#table(columns:(1.5fr,1.4fr,.7fr),align:(left,left,right),thead([Contracted graph $H_6$],[$d(H_6)$],[Mod 17]),
[Complete bipartite $K_(3,3)$],[$24 dot 30 dot 27^4$],[7],
[Triangular prism],[$24 dot 26 dot 27^2 dot 29^2$],[12],
[$D_2$ and $K_4$],[$24 dot 30 dot 24 dot 28^3$],[6],
[Three copies of $D_2$],[$(24 dot 30)^3$],[12])])
#small[For $S$, the off-diagonal entry is $+1$ when the matching preserves the labels in a pair, and $-1$ otherwise. The three determinant values are 526,848, 527,072 and 527,280. The possible final residues are 3, 5, 6, 7, 10 and 12. The squares modulo 17 are 0, 1, 2, 4, 8, 9, 13, 15 and 16.]
#pagebreak()
#head[Case A  /  One line through all three tags]
#sub[8   The central array]
In both cases the seven lines through $p$, with $p$ removed, partition the 42 points other than the pivot and tags into groups of six. Call a line avoiding both $p$ and $T$ a plain row. It takes one point from each group, since repeating a group repeats a pair. A line with just one tag takes one point from each of six distinct groups.

Suppose a line $F$ contains all of $T$. Its four other points are in distinct groups, called $H_0,dots,H_3$. Call these four points anchors and the five others in each $H_i$ low points. Write $V_0,V_1,V_2$ for the other groups. The three pivot lines corresponding to the $V$ groups exhaust the lines disjoint from $F$. The remaining nonpivot lines meet $F$ once. There are 18 one-tag lines and 20 plain rows, with five rows $R_i$ through each anchor.

The five rows through one anchor cannot share another point. In each other anchor group they use all five low points once. Thus the array of rows against low points has zero diagonal blocks and twelve off-diagonal permutation matrices. Write $P_(i j)$ for the bijection from $R_i$ to the low points in $H_j$. Two rows in different groups cannot agree in two columns.

#sub[9   Exhausting the arrays]
Regard the four row groups and four low-point groups as eight vertices. The seven cells 01, 02, 03, 10, 20, 30, 12 form a spanning tree. Labeling along it makes the seven bijections identities. The six pairs of row groups require precisely that consecutive permutations in
$ I, P_(1 3), P_(2 3), P_(2 1), P_(3 1), P_(3 2), I $
disagree everywhere. For example, rows in groups 1 and 2 agree in column 0 exactly when their indices agree. Their entries in column 3 must then differ. This gives a six-step closed walk on the 120 permutations, with 44 choices of neighbor at each step.

Two tree normalizations yield the same 21,601 classes under simultaneous conjugation and the 24 index permutations. Expanding the representatives recovers 60,708,460 distinct walks. This equals the total obtained by summing the squares of the three-step walk counts to each vertex. No symmetry of a full configuration is assumed.

#sub[10   Completing the three remaining columns]
Each $V$ point occurs on three or four plain rows. It has its pivot line, at most one further line per tag and at most one row per anchor. Thus each $V$ column partitions the 20 rows into classes of sizes $4,4,3,3,3,3$. Each of the four row groups uses five distinct symbols out of six and misses just one. Each triple misses a row group, so the four triples miss different groups. In a class no pair may already share a point. No row pair can occur in classes of two different columns.

Enumerate two disjoint compatible quadruples and four triples, one omitting each row group. Over all representatives there are 19,877,413 partitions. Store the 24 row pairs of each. Testing for three disjoint pair sets gives *81 arrangements across 63 central arrays*. An independent enumeration by six-color assignments agrees on every input.
#pagebreak()
#head[Case B  /  Three distinct pair lines]
#sub[11   What the pair lines prescribe]
Number the tags $t_0,t_1,t_2$. Write $F_i$ for the line through the two tags other than $t_i$. Each $F_i$ has five other points called anchors of type $i$. No two types share a point, since their lines already meet in a tag. The other 27 points of the seven groups are ordinary. The 46 lines consist of seven pivot lines, three pair lines, five one-tag lines per tag and 21 plain rows.

A pair line $F_i$ uses five groups, so two of its three disjoint neighbors are pivot lines. At most one plain row misses $F_i$. An anchor of type $i$ lies on its pivot line and $F_i$. It can occur on at most one further line with a tag, which must be $t_i$. Thus it occurs on four or five plain rows.

#sub[12   Enumerating the anchor choices]
Represent each plain row by its three anchor labels in type order, using symbols 0–4 for anchors and 5 for an omission. Each coordinate has frequencies $(5,4,4,4,4,0)$ up to rearranging the anchors, or $(4,4,4,4,4,1)$. Every projection onto two coordinates is injective. Two repeated anchors would repeat a point pair, and an omission occurs at most once in its coordinate. This allows a row to omit several types at once.

Equivalently, fill 21 cells of a six-by-six partial Latin square. The first two coordinates locate cells and the third supplies their colors. Enumerate all sets of occupied cells with the specified margins, then assign colors with no repeat in a row or column and the prescribed multiplicities. Colors of equal status may be named in order of first use. The omission symbol stays fixed. Try every type order and every allowed relabeling to classify the results. The second implementation also verifies each orbit size against its stabilizer.

#block(text(size:10.4pt)[#table(columns:(1.6fr,1fr,1fr,1fr,1fr,1.25fr),align:(left,right,right,right,right,right),thead([Omissions],[0],[1],[2],[3],[Total]),
[Representatives],[123],[2,059],[16,248],[34,236],[*52,666*])])
#sub[13   Assigning the seven groups]
Each group can contain at most one anchor of each type. Their row sets must be disjoint. An ordinary point is in at least three plain rows, since only its pivot line and at most three one-tag lines can contain it otherwise. If $k$ anchors occupy $s$ rows in a group, require $s+3(6-k)<=21$. Start each group with the least unused anchor and try zero, one or two compatible partners. Append empty groups as needed to reach seven. This lists every partition up to the order of the groups and gives *259,649 choices on 31,558 representatives*.

Fill the groups in order of increasing numbers of free rows. Partition the free rows into $6-k$ ordinary classes of size at least three. Never put together two rows already sharing a point. Pick one free row, try every compatible class containing it and recurse on the rest. A second search assigns rows to colors one at a time. After a group is filled, forbid all pairs of rows in each new class from sharing any future class. Both searches leave *six arrangements*, three on each of two central arrays. Each has 31 prescribed lines.
#pagebreak()
#head[Why none of the 87 arrangements extends]
#sub[14   Six Case B certificates]
In each Case B survivor, a point $x$ already has six lines through it. These cover $1+6 dot 6=37$ points. The seventh line needs six of the nine points outside that union. Five other prescribed lines avoiding $x$ cover those nine. A new line through $x$ can take at most one point from each covering line. Thus at most five are possible.

For the input order in `bsecond/arrays.txt`, number the pivot lines 0–6, the pair lines 7–9, and the plain rows 10–30. Give point $j$ in group $i$ the number $6i+j$, starting at zero. The tags are 42–44 and the pivot is 45. In each array take $x=0$. Lines 0, 7, 10, 11, 12 and 13 contain it. The following data suffice to check the contradiction.
#block(text(size:10.4pt)[#table(columns:(.72fr,2.74fr,1.57fr),thead([Array],[Nine available points],[Covering lines]),
[1],[10, 17, 20, 26, 32, 35, 38, 40, 42],[22, 16, 5, 6, 8],
[2],[11, 16, 20, 26, 32, 34, 37, 39, 42],[19, 14, 5, 6, 8],
[3],[10, 17, 20, 26, 32, 35, 37, 39, 42],[18, 24, 5, 6, 8],
[4],[11, 16, 20, 28, 31, 35, 38, 39, 42],[14, 17, 9, 28, 5],
[5],[10, 17, 20, 28, 31, 34, 38, 39, 42],[21, 16, 27, 5, 8],
[6],[11, 16, 20, 28, 31, 35, 37, 39, 42],[19, 14, 5, 6, 8])])

#sub[15   The 81 Case A certificates]
There are 28 prescribed lines in each Case A survivor. Select a point $x$ on five of them. These cover 31 points. Among the 15 remaining, call a set a clique when each pair is already on a prescribed line avoiding $x$. The witnessing lines may differ from pair to pair. Any new line through $x$ can take at most one member of a clique.

For every input, the archive specifies $x$ and at most five cliques covering at least 14 of the 15 points. They cover all 15 in 74 inputs. If one point is left out, at most one of the two new lines through $x$ can use it. Hence some new line through $x$ must take six points from at most five cliques. This is impossible.

#sub[An additional check using all possible new lines]
The program `last.py` reconstructs the prescribed lines and lists every seven-point set on points of degree below seven that contains no previously used pair. Even if all these new lines could coexist, some points could never reach degree seven. There are at least two such points in each Case A input and at least 23 in each Case B input.

#call[*Conclusion.* A 46-line packing would yield one of the two cases. The enumerations and certificates exclude both. Together with the construction of 45 lines, this gives the proposed value $A(46,12,7)=45$.]

#small[*Verification boundary.* Lean proves the local obstructions and checks the prescribed subfamilies in the certificates. The translation from arrays to these subfamilies, the geometric reductions and the completeness of the enumeration are justified by the surrounding mathematical arguments and software.]
#pagebreak()
#head[Construction and reproduction]
#sub[16   An explicit family of 45 lines]
Each entry lists one seven-point line. The labels run from 0 to 44. Point 45 is unused. The lists reproduce `Base46.lean`. Checking all 945 pairs gives 945 distinct values.
#block(text(size:10.0pt)[#table(columns:(1fr,1fr,1fr),inset:(x:8pt,y:3pt),thead([Lines 1–15],[Lines 16–30],[Lines 31–45]),
[3, 8, 14, 20, 26, 32, 38], [7, 10, 14, 19, 30, 35, 39], [6, 11, 14, 24, 25, 33, 40],
[4, 9, 15, 21, 27, 33, 39], [0, 3, 7, 9, 11, 13, 17], [7, 12, 15, 22, 26, 31, 41],
[1, 8, 11, 21, 23, 31, 35], [4, 8, 13, 22, 30, 36, 40], [0, 5, 21, 24, 26, 30, 43],
[2, 9, 12, 19, 24, 32, 36], [0, 8, 12, 25, 28, 39, 42], [1, 7, 33, 36, 38, 42, 43],
[5, 8, 17, 19, 29, 33, 41], [1, 9, 10, 26, 29, 37, 40], [2, 6, 8, 10, 15, 16, 43],
[6, 9, 18, 20, 30, 31, 42], [5, 9, 16, 22, 25, 35, 38], [9, 14, 23, 28, 34, 41, 43],
[1, 3, 6, 19, 22, 27, 28], [7, 8, 18, 24, 27, 34, 37], [11, 18, 22, 29, 32, 39, 43],
[2, 4, 7, 20, 23, 25, 29], [2, 3, 5, 31, 34, 39, 40], [12, 17, 20, 27, 35, 40, 43],
[3, 10, 18, 21, 25, 36, 41], [0, 4, 6, 32, 35, 37, 41], [0, 10, 20, 22, 33, 34, 44],
[4, 11, 16, 19, 26, 34, 42], [3, 12, 16, 23, 30, 33, 37], [1, 4, 5, 12, 14, 18, 44],
[1, 13, 16, 20, 24, 39, 41], [4, 10, 17, 24, 28, 31, 38], [2, 11, 27, 30, 38, 41, 44],
[2, 14, 17, 21, 22, 37, 42], [2, 13, 18, 26, 28, 33, 35], [3, 15, 24, 29, 35, 42, 44],
[0, 15, 18, 19, 23, 38, 40], [0, 14, 16, 27, 29, 31, 36], [6, 17, 23, 26, 36, 39, 44],
[5, 11, 15, 20, 28, 36, 37], [1, 15, 17, 25, 30, 32, 34], [7, 16, 21, 28, 32, 40, 44],
[6, 12, 13, 21, 29, 34, 38], [5, 10, 13, 23, 27, 32, 42], [13, 19, 25, 31, 37, 43, 44]
)])
#sub[17   What to rerun]
Run `sh check.sh` from the archive root for the computations, using the dependencies listed in the README. Start with the two core enumerations, compare all per-pattern counts, and regenerate the local certificates from the resulting files. The separate Lean instructions explain how to replay the checked modules with the pinned Mathlib dependency. To check the final obstruction alone, run these commands from the same directory with a standard Python installation.
#block(width:100%,fill:rgb("EFF6F4"),inset:9pt)[#text(size:9.5pt)[```sh
python3 lower.py
python3 last.py caseA/Acase/triples.txt bsecond/arrays.txt
```]]
These short checks validate the construction and rule out extensions of the listed inputs. The full run also checks how the searches produced those inputs.

#sub[Background and provenance]
#small[
A. E. Brouwer, #link(brouwer)[Bounds for constant weight codes], table for $A(n,12,7)$. The table supplies the comparison bounds and credits the known construction. H. Gropp’s #link(gropp)[conference slides] identify the $46_7$ and $47_7$ existence questions among the small unresolved cases. These references do not establish priority.

The incidence-matrix approach was informed by J. Tripodo’s #link("https://hexagonmath.org/pdf/2611.00901v1")[work on the 59-point problem]. The #link(github)[general cut inequality and its Lean files] were recorded separately under Jasonodomjr2, commit `11ec224`. That public record concerns the cut theorem only. This draft combines the two searches and the pivot argument for review.]
