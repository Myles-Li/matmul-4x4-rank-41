# Three uncorrected tensors on two rows

Here is the alternative to the [geometric argument on three tensors](../planes/three-two.md). In the second row of the [table](system.md), $Z$ has dimension two. Let $U$ be the space of uncorrected tensors and set $E=Z^*$. Each $u\in U$ defines a map $E\to K,\ e\mapsto C_e u$, since its coefficients lie in $s(Z)$. Each nonzero $u$ has rank two. Thus $C_e:U\to K$ is injective for each $e\ne0$, so $\dim U=3$. Dimension four would give a pencil of invertible maps, impossible over $\mathbb C$. The images of the pencil span $K$ by the same argument.

## The array of products

Let $D=J^*$, let $R(M):D\to E$ be the transpose of $z\mapsto R_{s(z)}(M)$ on $Z$, and write $F(M,e)=MC_e$ in $\operatorname{Hom}(U,O)$. Put


$$
W_0=\ker(R|_L),\quad q=\dim R(L),\quad
 Y=\langle F(W_0,E)\rangle,\quad h=14-q.
$$


Denote by $S_0$ the span of the maps


$$
x\longmapsto F(M,R(N)x)+F(N,R(M)x),\qquad M,N\in L.
$$


They are the arrays obtained by taking the word $w_u$ of each tensor, multiplying by the two diagonals $D_M,D_N$, applying the output map, and evaluating on $x$. This follows from the two equations of the simultaneous system with zero correction. For the span of the coordinatewise products of first reads on $L$, the array map has a kernel of dimension at least $h$. Indeed fix a member of $W_0$ with maximal coordinate support there and multiply by the reads of every other member of $W_0$. This is injective on $W_0$. Hence


$$
\dim S_0+h\le38. \tag{1}
$$


Equality forces the products to span the entire active word space. This is the count in `PlainSquares`.

We record three facts about $F$.

* For a nonzero $e$, the kernel of $F(-,e)$ has dimension at most four, since its matrices kill a three-space.
* The span $F(L,E)$ has dimension twelve. In fact a nonzero annihilator would give a map $O\to U$ whose composites with every $C_e$ belong to the two-dimensional annihilator of $L$, using trace duality. By injectivity for $e\ne0$ these composites would span that annihilator. Their common row support has dimension at most three, contrary to full support on the $O$ side of the chosen pencil.
* Some $e_*\ne0$ has $F(-,e_*)$ injective on $W_0$, and $h\le8$. Choose $u$ whose word has the full joint support. If $M\in W_0$ kills $C_E u$, the block and the remaining word term both vanish, so $D_M w_u=0$. This now holds for every word in the family. The polarized identity implies $MC_e=0$ for every $e$, since the vectors $R(N)x$ span $E$ by radial row detection. Thus $M=0$, proving the dimension bound. Some $C_{e_*}U$ contains the plane $C_E u$. Indeed the pencil induced from $U/\langle u\rangle$ to $K/C_E u$ has a singular member. Its kernel gives a second independent vector mapped into the plane. This proves injectivity.

See `PlainTests`, `PlainContain` and `PlainWitness`. In particular $6\le q\le8$ and $\dim Y\ge h$.

## Restricting the row variables

Restrict every map on $D$ to $\ker b$, for $0\ne b\in D^*$, and denote new dimensions by primes. Set $E_b=\{e:e\otimes b\in R(L)\}$, $d=\dim D$, $a=\dim Y$, $s=\dim S_0$. The reduction in $q$ is $\dim E_b$. We have $Y\subset Y'$ and


$$
\begin{aligned}
 \dim E_b=1 &\quad\Longrightarrow\quad s-s'\ge 10-q',\\
 \dim E_b=2 &\quad\Longrightarrow\quad s-s'\ge\max(a,a'-1).
 \end{aligned}
$$


Indeed the kernel on arrays includes all products with both first arguments in $W_0'$. In the line case these give $F(W_0',e)$ for a generator $e$ by polarization, of dimension at least $\dim W_0'-4$. In the full case they include $Y$, and span $Y'$ up to one possible missing antisymmetric combination of two lifts of a basis of $E$. These are `PlainScore` and `PlainSlice`.

If $2q>3d$, some $E_b=E$, since the spaces of allowed $b$ for two basis vectors each have dimension at least $q-d$. If $q=2d-1$ some $E_b$ has dimension one by the single defining equation. When $q=2d$, we can attain $a'\ge a+\lceil(12-a)/d\rceil$. Take the restrictions corresponding to a basis of $D^*$. Their enlarged kernels together span $L$, so the sum of gains in $Y$ is at least $12-a$.

Here are the resulting counts, with $d=4$ initially.

* At $q=8$, a full cut costs at least six. In the remaining full space on three variables the growth bound gives successive costs at least $7,9,11$, a total of at least 33 including the first cut.
* At $q=7$, two full cuts cost at least seven each. On two variables with $q=3$ a line cut costs eight and the last full cut costs eleven. Again the total is at least 33.
* At $q=6$, suppose first there is no common null vector. A full cut would cost eight and leave $q=4,d=3$. There is a cut with $E_b\ne0$ there. A line cut costs seven and leaves the preceding two-variable bound of nineteen. A full cut costs eight and leaves $q=d=2$ without a common null vector. A singular member in this binary pencil supplies a line cut, since a full cut would give a common null vector. Thus the last two cuts cost at least nine and ten. These bounds contradict (1).
* Still at $q=6$ without a common null vector, suppose no full cut is available. Choose two independent $e$'s giving injectivity on $W_0$, possible by openness at $e_*$. Their two spaces of allowed $b$ have dimension at least two each, and intersect trivially. They therefore supply a basis of $D^*$. For each basis direction $b$, mixed products with $W_0$ give at least eight dimensions of arrays supported on $b$. This gives 32, again too many.
* A common null vector at $q=6$ leaves a full space on three variables. Starting at $a\ge8$, growth gives costs at least $9,10,11$. Equality in (1) is forced.

These restrictions are formalized in `PlainShort`, `PlainFull`, `PlainPartial` and `PlainLimit`. Finally take a common null vector $x\ne0$. Every array vanishes there. Equality means all active words are spanned by the products, so every output matrix on the joint support of the $w_u$ kills $x$. On the remaining active labels the first reads must inject on $L$. Otherwise a nonzero $M$ in their kernel would satisfy $M(Bx)=0$ for every $B$, by correctness. At least fourteen remaining labels are needed, and the joint support requires at least thirty to give the arrays. This contradicts $14+30>38$ and concludes `PlainExclusion`.
