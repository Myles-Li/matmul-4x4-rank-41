# Column-preserving input pairs

Use [the radial setup](radial.md) in either orientation. The formula has forty nonzero terms and $m\le38$ active terms. Neither full column support nor independence of the inactive first reads is needed.

## 1. The quotient has rank at least four on each such pair

Suppose

$$
B=zv^t\in F\setminus0,\qquad B_p=z(v')^t .
$$

Then $z\in Y$, and $v,v'$ are independent by general-flag eigenword avoidance. On the ten-space $L_z=\{M\in L:Mz=0\}$ define

$$
\Phi(M)=[D_M D^{-1} V(B)]\in
                             \mathcal N/V(Y\otimes R) .
$$

The dimension of $L_z$ uses the absence of rank-one members in $S$, and membership in $\mathcal N$ results from decoding against both radial matrices. If the rank were at most three, $\mathcal P=\ker\Phi$ would have dimension at least seven. Write

$$
D_M D^{-1} V(B)=V(H_M),\quad H_M\in Y\otimes R,\qquad
       M H_{M'}=M'H_M\quad(M,M'\in\mathcal P),
$$

where the exchange follows by diagonal commutation.

Let $I_1$ be the support of $V(B)$ together with all inactive labels, $I_2$ its complement among the forty terms. Write $U_0$ for the space of second matrices killed by the second reads on $I_2$, and $D_0$ for their total physical column support, namely the span of the columns of all matrices in $U_0$. Write

$$
u=\dim U_0,\quad d=\dim D_0,\quad s=\dim\{w:z w^t\in U_0\}\ge2 .
$$

Let $K_0$ be the unrestricted first matrices with all first reads on $I_1$ zero, and $k=\dim K_0$. The original formula gives $K_0 D_0=0$, and the kernel of $M\mapsto H_M$ on $\mathcal P$ lies in $K_0$. We need only this inclusion. All $H_M$ lie in $U_0$.

For a fixed vector $b$, consider $M\mapsto H_M b\bmod z$ on $\mathcal P$. Rank two would force its kernel to kill all of $Y$ by exchange, impossible since the kernel has dimension at least five whereas only two first dimensions in $L$ kill $Y$. In rank one write $H_M b=\alpha(M)t\bmod z$. Then $Mt=\alpha(M)a$ for some fixed $a$, by exchange. This $a$ is nonzero since killing $z,t$ in $Y$ would leave only six dimensions in $L$. Here $L\to\operatorname{Hom}(Y,O)$ is onto by independence of $Ay,Ny$. Two independent directions $t\bmod z$ arising from different $b$'s would leave at most two dimensions in the restriction of $\mathcal P$ to $Y$, also impossible. Thus all nonzero column maps modulo $z$ have the same image line, and the fixed nonzero map $M\mapsto Mt$ forces their $\alpha$'s to be proportional. Consequently

$$
\operatorname{rank}H\le s+1,\qquad k\ge6-s .
$$


This excludes $d=4$. A general $Y$ avoids the finite list of fixed column lines from possible supports, excluding $d=1$. For the same reason $U_0$ has at least two independent column directions carrying at least $s$ rows each. If just one direction were possible for a fixed $U_0,s$, it would be on this finite list of exceptions.

## 2. The two support counts

We use the [rectangular estimates](../rectangles/rectangle-bounds.md). In addition any eight-dimensional space of first matrices costs at least 24. In the minimal rectangle of §1 of that appendix this already holds when the side sum is at least seven. Otherwise the only possibilities up to transposition are the full four-by-two rectangle and a hyperplane in three-by-three. The first costs 26. A rank-one normal in the second allows four output pivots by deleting the row containing the missing entry, leaving the full two-by-three space at cost 20. For a normal of rank at least two each projection of the rank-one family has tangent rank two at a general point. The rank-eight pairing of §2 of the appendix gives quotient dimension at least four, hence cost at least $20+4=24$. Restricting to the kernels of independent first reads now gives cost at least $u+16$ for any $u\ge8$.

Suppose $d=3$. Then $k\le4,\ u\ge 2s+1$, using the two independent column directions and one further dimension outside their plane. Split the inner space into $D_0$ and a one-dimensional complement. The $I_1$-reads on first matrices killing $D_0$ have rank $4-k$. Use these unused directions to cancel terms when multiplying second matrices in $U_0$. Conversely on $K_0$, second directions in $D_0\otimes R$ cancel $12-u$ outside terms. The remaining product spans $4k$ outputs. Writing $c(U_0)$ for the multiplication cost on $U_0$ gives

$$
|I_1|\ge c(U_0)+4-k,\qquad |I_2|\ge 4k+12-u.
$$

For $s=2$, $k\ge4$ and $c(U_0)\ge u+13$ from the five-dimensional estimate. The sum is at least 41. For $s=3$ and $u=7$ the cost is at least 24. Indeed the first evaluations distinguish the four entries of the column acting on the third direction of $D_0$, by the total column support. Use this column to eliminate four terms after restricting $U_0$ to the six dimensions on the first two directions, which still cost 20. Thus $c(U_0)\ge u+16$ also at seven, and $k\ge3$ gives at least 41 in total. For $s=4$ the two full columns force all $I_2$-second reads onto one support plane. Then $|I_2|\le8$, so $k=2,\ u=12$. This is a full inner-three space of cost at least 31. The total is at least $31+2+8>40$.

Suppose $d=2$. Here $Y\cap D_0=\langle z\rangle$, so $\operatorname{rank} H\le s$ and $k\ge7-s$. In the inner $2+2$ split of the appendix §5 let $a=8-k\le s+1$, $b=8-u\le8-2s$. If $a=0$, at most eight first coefficients on a plane would compute on $u\ge4$ dimensions. Otherwise

$$
|I_1|\ge C(8-b)+a,\qquad |I_2|\ge C(8-a)+b,\qquad
 (C(3),\ldots,C(8))=(12,14,18,20,24,26).
$$

The choices with sum of these lower bounds at most forty are exactly
$(s,a,b)=(2,2,4),(2,3,4),(3,4,2)$.
In each, $u=2s$. The set of lines in $D_0$ carrying $s$ or more rows is closed by minors. For a proper subset it would be finite and avoided by general $Y$. Thus it is the whole projective line. The two independent column directions give a direct sum decomposition of $U_0$, and their sum must carry the intersection of the same two row spaces, forcing equality of those spaces. Hence $U_0=D_0\otimes H_s$.

For $s=2$, multiplication on this full block after cancelling the $a$ terms still requires sixteen remaining original outputs. Indeed the scalar bilinear forms span at least fourteen dimensions. Otherwise retaining a basis and changing the output matrices would contradict the lower bound. If fourteen or fifteen terms suffice, the projection of the original output matrices modulo $O\otimes H_2$ has rank at most one, since these projections give relations on the scalar products. This contradicts the ten-label cap in the appendix §5. Replacing 14 by 16 in the first bound excludes both choices with $s=2$. At $s=3$, equality leaves twenty terms computing a full four-by-two times two-by-three product of rank at least twenty. The scalar products must be independent, so all twenty original outputs have rows in $H_3$, contrary to the hyperplane cap of eighteen.

We conclude $\operatorname{rank}\Phi\ge4$. Thus $n\le15$ excludes every such pair and gives

$$
f\le 2e-2.                         \tag{7}
$$

Indeed the $f$-space of pairs in $Y\otimes E$ is disjoint projectively from the Segre variety of dimension $e+1$.

## 3. A projective surface at $n=16$

Let $Q_*=\mathcal N/V(Y\otimes R)$, now of dimension four. Each column-preserving input pair gives a surjective $\Phi$ with six-dimensional kernel $\mathcal P$. Choose a linear section $A$ of restriction from $L$ to $Y$ and extend the quotient map to a linear map $\pi:\mathbb C^m\to Q_*$. For such a pair define

$$
\mathcal R(z,v)(a,b)=\pi D_{A(a b^t)} D^{-1} V(zv^t),
                             \qquad a\in O,\quad b\in Y^* .
$$

On $b(z)=0$ this represents $\Phi$, since the two radial directions give zero in the quotient. Write $\overline{\mathcal R}$ for the resulting tensor in
$\operatorname{Hom}(O,Q_*)\otimes(Y/\langle z\rangle)$.

For a general $z$ avoiding every proper physical column support on the finite list, the map $M\mapsto H_M$ on $\mathcal P$ is injective by $K_0 D_0=0$. As in §1 each map $M\mapsto H_M b\bmod z$, now for a column evaluation $b$, has rank at most one. Such a linear space has a common image line or a common scalar factor by the minors of sums. A common scalar factor would give rank at most five for $H$, and so would the zero space. Therefore the common image line is $\langle t\rangle\bmod z$. If $Mt$ were ever nonzero on $\mathcal P$, exchange would force a common scalar factor again. Thus $\mathcal P$ is exactly the six-space killing $z,t$, and

$$
\overline{\mathcal R}(z,v)=J\otimes[t],
                  \qquad J:O\longrightarrow Q_*\text{ invertible}.
$$

For any fixed such $z$ the permissible rows form a space of dimension at most two. Indeed the map from these rows to the displayed tensors is linear, and no nonzero row maps to zero. For two independent invertible first factors the other factors would have to coincide projectively. A nonzero singular combination of the first factors would violate the surjectivity of $\Phi$. Hence the first factor is fixed up to scale and the rows inject into $Y/\langle z\rangle$.

Suppose every general column in $Y$ admits a pair. Choose a nonzero row rationally over a dense open set by solving the linear conditions, and take the graph closure $\Gamma$ in $\mathbb P(Y)\times\mathbb P(R)$. It is an irreducible projective surface. The conditions defining a column-preserving pair are closed, since the mate depends linearly on the input in $F$. The displayed tensor remains simple everywhere by the minors in local charts, and is nonzero with invertible first factor by the rank-four result on all supports. The first factor defines a morphism to $\mathbb P\operatorname{Hom}(O,Q_*)$, locally obtained by any nonzero column. Its projective image avoids the determinant hypersurface and hence is a single point. Applying a functional taking value one on that fixed representative to the unreduced $\mathcal R$ gives a linear map

$$
q_0:Y\otimes R\longrightarrow Y,\qquad
                    q_0(zv^t)\notin\langle z\rangle\quad\text{on }\Gamma .
$$


In $\mathbb P((Y\otimes R)\oplus Y)$ take the union of the lines joining $[zv^t,0]$ to $[0,z]$ at the points of $\Gamma$. This is a closed set of dimension three. It is the image of the projectivization of the direct sum of the two corresponding tautological lines, and the first component when nonzero recovers the base point. The graph of $q_0$ has codimension three, so meets it. The first component at an intersection cannot be zero, contradicting the displayed avoidance. Consequently

$$
n=16\ \Longrightarrow\ f\le2e.       \tag{8}
$$

For $f>2e$ the space of pairs would meet $z\otimes E$ nontrivially for every column $z\in Y$.
