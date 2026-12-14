# Five paired rows at a twelve-dimensional simultaneous kernel

## 1. Statement and notation

We prove a conditional exclusion for exact complex $4\times4$ matrix multiplication. In the terminology of the parameter enumeration this is profile 15. The other profiles require separate arguments.

Let $O,K,R$ have dimension four over $\mathbb C$. We use coordinate transposes for duality, without complex conjugation. The three variables are

$$
M\in O\otimes K^*,\qquad B\in K\otimes R,\qquad
            C\in O^*\otimes R^* .
$$

Assume a formula with exactly forty nonzero terms computes $\langle C,MB\rangle$ for all three variables. Each term is a product of one linear form in each variable. Write its forms as $a_i(M)=\langle A_i,M\rangle,\ V_i(B),\ w_i(C)=\langle C,W_i\rangle$.

Two original first coefficients span a two-space $S=\langle A,N\rangle\subset O^*\otimes K$ with no nonzero rank-one member, a member of rank at least three and total column support $O^*$. Call these two labels the anchors. Changing the basis of $S$ never changes the original labels. On $L=S^\perp$ only the other 38 terms are needed. With lower case $a,V,w$ denoting their vectors of values, $W=w^t$ and $D_M=\operatorname{diag}(a(M))$, we have

$$
W D_M V(B)=MB,\qquad V^t D_M w(C)=M^t C\quad(M\in L).
                                                                    \tag{1}
$$

Here and below $W_i$ are the original synthesis matrices. Both $V,w$ are injective. For instance, $V(B)=0$ would imply $MB=0$ for all $M\in L$, putting a rank-one matrix in $S$ if $B\ne0$. Also $a$ is injective on $L$.

At general $y\in K^*$, set

$$
Y=\ker y,\quad Z=\langle Ay,Ny\rangle,\quad
  P=Z^\perp=\langle x,p\rangle,\quad X=x y^t,\quad X'=p y^t .
$$

The space $P$ has dimension two by the pointwise dependence criterion of [the rectangular appendix](rectangle-bounds.md) §4.1. Take a general ordered basis $x,p$ and assume $D_X,D_{X'}$ invertible on all 38 labels. Let $T=D_X^{-1}D_{X'}$. Consider

$$
\begin{split}
   \mathcal F&=\{(B,B'):V(B')=T V(B)\},\\
   E&=\left\langle (b^t B,b^t B'):(B,B')\in\mathcal F,\ b\in K^*\right\rangle
                     \ \subset R\oplus R,\\
   G&=\{C:w(C')=T w(C)\text{ for some }C'\},\qquad T_*C=C'.
 \end{split}
$$

The integer $f$ is $\dim\mathcal F$, $e=\dim E$, $r$ is the dimension of the first projection of $E$, and $n=\dim(\ker WD_X\cap\ker WD_{X'})$. The usual further parameter $g$ is the dimension of $G\cap(Z\otimes R^*)$.

**Theorem.** Under the assumptions above, the general values

$$
(f,r,e,n)=(5,3,5,12)                       \tag{2}
$$

are impossible. In particular the five-tuple $(5,3,5,3,12)$ does not occur. The proof does not need to assume $g=3$.

**Proof plan.** The [rectangular appendix](rectangle-bounds.md) proves the numerical estimates, using the rank-26 theorem listed in the [source catalogue](sources.md). Below we derive the structure of the paired rows, then show that at least five independent output tests are supported on individual groups of equal diagonal entries. The two possible forms of the remaining row pair are excluded in [Independent rows](independent.md) and [Proportional rows](proportional.md).

General means on a nonempty Zariski open subset. The choices of $y$ and of a basis of $P$ form an irreducible family over a dense open subset, using local bases of the kernel of two independent equations. Equalities of diagonal entries are rational equations, so the partition into groups of equal entries of $T$ is fixed there after shrinking the open subset. In statements about supports one can also work at the geometric generic point. There are only finitely many coordinate subsets in question, and each space defined by the original coefficients and one such subset is fixed. This allows simultaneous avoidance of all exceptional fixed subspaces used below.

## 2. The two kernels

Equation (1) gives

$$
\begin{gathered}
  y^tB=y^tB'=0,\qquad x^t C'=p^t C,\\
  C' B^t=C(B')^t\qquad ((B,B')\in\mathcal F,\ C\in G).          \tag{3}
 \end{gathered}
$$

Indeed $XB'=X'B$ and $x,p$ are independent. For the last identity, commutation with $D_M$ places the difference in $S$. Its evaluation on $y$ vanishes, so independence of $Ay,Ny$ kills the difference.

Because $w$ is injective, the rank of the two stacked maps $W D_X,W D_{X'}$ is $32-\dim G$. The same statement with $V^t$ in place of $W$ gives rank $32-f$. Thus (2) implies

$$
\dim G=6,\qquad
 \ker WD_X\cap\ker WD_{X'}=V(Y\otimes R),\qquad
 \dim(\ker V^tD_X\cap\ker V^tD_{X'})=11 .                       \tag{4}
$$

The last intersection contains $w(Z\otimes R^*)$ of dimension eight.

No general $Z$ contains a given fixed line. Otherwise the two anchor maps modulo this line are pointwise dependent and together span a three-space. A nonzero combination therefore has rank at most one. Also no general $Z$ lies in a given proper fixed space by full column support. Consequently no fixed nonzero vector belongs to general $P$. In particular if $A$ has rank at least three, then $x^t A,p^t A$ are independent for a general basis. For the dimension of the family of planes $P$, fixing $P$ puts $y$ in the common kernel of

$$
x^t A,\ p^t A,\ x^t N,\ p^t N .             \tag{5}
$$

Their span has dimension at least two. The fibers in projective $y$ have dimension at most one, so the planes form a family of dimension at least two.

## 3. Column restrictions

Here the bounds and coefficient caps all refer to the rectangular appendix. In either orientation of (1), a matrix with coordinate support in some set $I$ is multiplied using only the labels in $I$. If $M\in L$ has $a(M)|_I=0$, it kills the total column space of all such second matrices. For tests $C$ it is $M^t$ that kills their columns.

### 3.1 No input pair with a common column

Assume $B=z h^t\ne0,\ B'=z(h')^t$ form an input pair. Put $u=D_X^{-1}V(B)$. On $L_z=\{M\in L:Mz=0\}$, of dimension ten since $S$ contains no rank-one matrix, (4) gives

$$
D_Mu=V(H_M),\qquad H_M\in Y\otimes R .
$$

Commutation and (1) give $M H_N=N H_M$ for all $M,N\in L_z$. Each column of $H_M$, reduced modulo $z$, defines a linear map on $L_z$. If its rank is $j>0$, its kernel kills $j+1$ independent column directions including $z$. But $10-j>4(3-j)$. Thus every $H_M$ has all columns on $z$.

Let $I$ be the support of $u$, and $D$ the total column space of all matrices whose $V$-values are supported in $I$. The kernel of $M\mapsto D_Mu$ in $L_z$ has dimension at least six and kills $D$, so $\dim D\le2$. It contains $z$. The fixed line case is impossible because a general $Y$ avoids every line on this finite list. Thus $\dim D=2$. Matrices in $L$ killing $D$ have dimension at most seven, as an anchor of rank at least three imposes at least one condition on the eight-space killing $D$. At least three independent rows on $z$ are therefore supported in $I$.

The line $z=Y\cap D$ varies in $D$. More explicitly, if only one line for this fixed $I$ allowed three rows, general $Y$ would avoid it. Hence the physical space supported in $I$ contains at least six dimensions of $D\otimes R$. Outside $I$ the active second forms have projected rank at most two away from $D^\perp\otimes R^*$, allowing at most sixteen labels. Yet those labels alone compute multiplication on the first kernel of dimension at least six, at cost at least twenty. This is impossible.

It follows that the combined columns of all $B,B'$ span $Y$. Otherwise the five-space of pairs would give a five-space of $2\times5$ matrices of minimum rank two, after expanding the paired rows in a basis of $E$. Taking a linear combination of the two rows would then give a $5\times5$ matrix pencil with every nonzero combination invertible, impossible over $\mathbb C$.

### 3.2 Output pairs on one column

Call $z\in Z\setminus0$ an output direction if some $C=z b^t\ne0$ in $G$ has $C'=z(b')^t$. We show that there are at most two such projective directions and that no such pair can deform to first order along a moving direction. We also bound the number of rows at a direction.

Put $u=D_X^{-1} w(C)$ and $L_z=\{M\in L:M^t z=0\}$. Again $\dim L_z=10$. On $L_z$, $D_Mu$ lies in the last kernel in (4). Its inverse image of $w(Z\otimes R^*)$ is a subspace $\mathcal P\subset L_z$ of dimension at least seven.

Take $z_1$ completing $z$ to a basis of $Z$. On $\mathcal P$, write

$$
D_Mu=w(z h_M^t+z_1 k_M^t),\qquad t_M=M^t z_1.
$$

The exchange gives $t_N k_M^t=t_M k_N^t$. Matrices in $L$ with transpose killing $Z$ form a six-space. Indeed, a loss in the two anchor conditions on that eight-space would put a rank-two member of $S$ on $Z$. Only finitely many rank-two directions exist, and general $Z$ differs from their fixed image planes. Thus the map $M\mapsto t_M$ is nonzero on $\mathcal P$. In rank at least two it forces $k_M=0$ throughout. In rank one it forces this on the kernel of $t$, of dimension at least six.

Write $I=\operatorname{supp}u$, and let $D$ be the total column space of

$$
\mathcal C_I=\{C:w(C)|_{I^c}=0\}.
$$

Any $M$ with $D_Mu=0$ kills $D$ under transpose. This excludes $\dim D=4$, as at least six dimensions were mapped into four. If $D$ is a hyperplane, take $z_1\notin D$, possible by §2. The kernel of $M\mapsto D_Mu$ has transposed matrices killing $D$, so $M\mapsto t_M$ is injective there. This excludes rank one of $t$, since otherwise at least six dimensions in its kernel would inject into four. In rank at least two all of $\mathcal P$ maps into $w(z\otimes R^*)$.

At most three dimensions of $L$ can kill this fixed hyperplane under transpose, by full column support of $S$. Thus $\mathcal C_I$ contains every row at $z$. It contains every row on a plane, since $z$ cannot be fixed as $Z$ varies. The active outside output matrices then have support in a plane and number at most eight, yet must handle a three-dimensional first kernel at cost at least twelve. This excludes the hyperplane case. A line $D$ is excluded by §2.

We have proved that $D$ is a plane and $z=Z\cap D$. For this fixed $D$ the intersection condition must hold generically, because the list of supports is finite. Modulo $D$ the two anchor maps are pointwise dependent and together span the quotient. Hence one pencil member has image $D$ and rank two. There are at most two such members up to scale. If the pencil contains an invertible matrix, each rank-two member gives a double zero or higher of the determinant quartic. Otherwise its normal rank is three. Three distinct drops to rank two would make all cubic three-minors proportional, so the third exterior power would have constant projective value. The image three-space would be fixed, contrary to full support.

We need a bound on the number of rows supported at $z$. Put

$$
s=\dim\{b:z b^t\in\mathcal C_I\},\qquad
   d_0=\dim\{M\in L:a(M)|_I=0\}.
$$

The kernel defining $d_0$ kills $D$ under transpose, hence lies in $\mathcal P$. All tests arising on $\mathcal P$ have columns in $Z\cap D$, giving $d_0\ge7-s$. Since $z$ varies in $D$, the existence of at least $s$ rows on $z$ implies $\dim\mathcal C_I\ge2s$.

The case $s=4$ is impossible by the same eight-versus-twelve count. Suppose $s=3$, so $d_0\ge4$. The active labels outside $I$ have output forms of rank $b=8-\dim\mathcal C_I\le2$ on $D\otimes R^*$. When computing on the first kernel of dimension $d_0$, we can also remove $b$ of them using that block of tests. The bound 14 rules out $b\le1$ by the ten-label cap. At $b=2$, the sixteen-label cap forces exactly sixteen outside labels and $d_0=4$. Now $\mathcal C_I=D\otimes H_3$ for a fixed three-space $H_3$. Indeed two column lines carrying three rows each already span the six-space, and at a third general line those rows must belong to the intersection of the two row spaces, forcing equality.

On this six-space use the original labels of $I$ together with both anchors, twenty-four in all. The freedom in extending the first matrix from its action by transpose on $D$ removes $8-d_0=4$ of these terms. The remaining twenty terms compute the full $4\times2$ by $2\times3$ product, with rank at least twenty by cyclic symmetry and the rectangular appendix. Their scalar products of first forms and test forms are therefore independent. The original second coefficients must all have their corresponding row support in $H_3$, by projecting the synthesis into the quotient by $K^*\otimes H_3$. This contradicts the hyperplane cap of eighteen. Thus $s\le2$.

If two independent pairs exist at the same $z$, take a general linear combination so that $I$ contains both supports. All four rows of the two pairs, including their mates, lie in the same at most two-dimensional row space.

### 3.3 First-order exclusion

Suppose that over $\mathbb C[\epsilon]/(\epsilon^2)$ a pair has both columns on $z=z_0+\epsilon z_1$, with $z_0,z_1$ a basis of $Z$ and ordinary first matrix nonzero. Repeat the construction of $\mathcal P$ over this ring. The module $L_z$ is free of rank ten because $M\mapsto M^t z$ has a unit four-minor. The three equations cutting out $\mathcal P$ leave a free rank-seven summand in the domain. Here and in the next steps this follows by pivoting on unit entries, then applying ordinary row and column operations to the remaining matrix of multiples of $\epsilon$. Each equation uses at most one pivot column.

The reductions of seven such independent parameters cannot all have $M^t z_1=0$, because only six ordinary dimensions kill all of $Z$ under transpose. Thus one component of $t_M$ is a unit for a suitable $M$. Set that component to zero on the other parameters. The exchange identity puts at least six free parameters into $w(z\otimes R^*)$ over the ring. Mapping six parameters to four leaves a kernel vector with nonzero reduction $M_0$.

Write $u=u_0+\epsilon u_1$. The equation $D_Mu=0$ implies that $a(M_0)$ vanishes on both supports of $u_0,u_1$, by first using the constant term and then the linear term where $(u_0)_i=0$. The corresponding supported tests include $z_0 b_0^t$ and $z_1 b_0^t+z_0 b_1^t$ with $b_0\ne0$. Their joint column span is $Z$. A general $Z$ is contained in no proper member of the finite list of fixed column spans. Thus $M_0$ kills the entire four-space under transpose, a contradiction.

## 4. The two evaluation planes agree

Define the output row-pair space

$$
\mathcal R=\{(b,b')\in R^*\oplus R^*: b'^t h=b^t h'
                                      \ \text{for every }(h,h')\in E\}.
$$

It has dimension three. Its two projections $J_x,J_p$ have dimension two. For example, the first projection is the annihilator of the two-space $\{h':(0,h')\in E\}$. The other assertion follows by swapping the general basis vectors. Equation (3) puts every row pair of $(C,C')$ in $\mathcal R$.

Consider

$$
C\longmapsto(x^t C,\ p^t C=x^t C',\ p^t C').
$$

Its image lies in $\{(a,b,c):(a,b),(b,c)\in\mathcal R\}$ of dimension $6-\dim(J_x+J_p)$. Its kernel consists of pairs having both column spaces in $Z$. If $J_x\ne J_p$ this kernel has dimension at least three. Choose three dimensions of it inside $Z\otimes\mathcal R$. Contract with a variable covector of $Z$. The resulting $3\times3$ binary pencil has at most two singular points by §3.2. At each such point the kernel has dimension one, since two independent pairs would have their first rows spanning $J_x$ and their second rows spanning $J_p$, whereas §3.2 puts their sum in a space of dimension two. The first and second rows here vary injectively with the pair because $T$ is invertible.

The determinant is a nonzero binary cubic and each zero is simple. At a repeated zero, a unit two-minor would reduce the remaining scalar equation to one vanishing modulo the square of the local parameter. A kernel vector with nonzero reduction would then give exactly the moving first-order column excluded in §3.3. A cubic cannot have at most two simple zeros on the complex projective line. This proves $J_x=J_p=J$.

Set $H_0=J^\perp\subset R$. By the description of the two projections,

$$
E=(H_0\oplus H_0)+\langle(h,h')\rangle,\qquad
                  h,h'\notin H_0.                                \tag{6}
$$

Both $C,C'$ belong to

$$
\mathcal H=\{C\in O^*\otimes J:p^t C h=x^t C h'\},\qquad
                      \dim\mathcal H=7 .
$$

In fact $C'h=C h'$ and $x^t C'=p^t C$ imply the equation first for $C$, then for $C'$.

## 5. Tests supported on one group

For a group of labels with common diagonal value $\lambda$, all tests supported there satisfy $C'=\lambda C$. Let $D$ be their total column space. It is fixed, and $p-\lambda x$ annihilates it. Thus $\dim D\le2$, since otherwise a fixed nonzero vector would belong to every general $P$.

If $\dim D=2$, the images of $Ay,Ny$ and every group column $A_i y$ in $O^*/D$ span at most a line. Indeed they are all killed by $p-\lambda x$ in that quotient. The anchor maps there are proportional, with one of rank two, and each group map projects to a constant multiple of this one by the pointwise dependence criterion. Exactly one projective member of $S$ has image in $D$, of rank two. The ten-label projection bound, including the two anchors, now leaves at most eight active labels in the group.

Three independent supported tests would cost at least twelve terms on unrestricted first matrices. Restriction to $L$ loses just one linear constraint on the action of $M^t$ on $D$, by the preceding description of $S$. Completing this hyperplane along a rank-one representative costs at most three more terms. Indeed such a representative exists because rank-one matrices span the rectangle, and its scalar coefficient times each of the three test coordinates is enough. Eight plus three is too small. For $\dim D=1$ the row space $J$ already bounds the number of independent tests by two. Thus **each group supports at most two independent tests**.

### 5.1 The common-row restriction and restoration of both anchors

A group cannot support two independent tests on a single row $v\in J$. Otherwise it supports $D\otimes v$ for a plane $D$ as above. Keep the active labels whose output forms are nonzero on these tests. Their first forms on $L$ span at least seven dimensions, since the first functionals needed for $u^t M Bv$, $u\in D$, are $D\otimes K$ modulo the one lost dimension. For a general $u$, all kept coefficients $w_i(u\otimes v)$ are nonzero. On $Bv=0$, multiplication of the vector of second readings by these weights produces relations among the first forms. The restrictions of the second forms consequently span at most one dimension.

Restore the two original labels which were removed on passing to $L$. Use the original formula for unrestricted $M$ and $Bv=0$, and quotient the dual of this space of $B$'s by the span of the kept second restrictions. Both original first anchor forms remain independent on unrestricted $M$. Hence for either anchor that participates in any of the tests, its second restriction lies in that same span. Discard anchors whose output forms vanish on all the tests.

The resulting $k$ labels compute the tests for unrestricted $M$. Their first forms span $D\otimes K$ at least, requiring $k\ge8$. If the second restriction rank is zero, they are on one support line, contradicting the seven-label cap. If it is one, $k\le9$ by the projected line cap. The same weighted relation with a general $u$ now on the unrestricted first space gives first rank at most $k-1$. Thus $k=9$ and the first forms span exactly $D\otimes K$, violating the eight-label plane cap.

## 6. A rank test on two first readings

Let $d$ be the sum of the dimensions of single-group test spaces. Their sum is direct by disjoint supports and injectivity of $w$. If $d<6$, then

$$
G+T_*G=\mathcal H .                          \tag{7}
$$

Otherwise $w(G)$ would be invariant under $T$ and would split by projection onto its groups, as the projections are polynomials in $T$.

Assume $d<6$. All

$$
(Cb,C'b),\qquad C\in G,\quad b\in R,
$$

span the hyperplane $D'=\{(u,v)\in O^*\oplus O^*:p^t u=x^t v\}$.

When $h,h'$ are independent modulo $H_0$, the map $C\mapsto(Ch,Ch')$ identifies $\mathcal H$ with $D'$. On $C,C'$ it gives the required pairs at $b=h,h'$, so (7) suffices. When $h'=\mu h\bmod H_0$, $C\mapsto Ch$ takes $G$ onto $(p-\mu x)^\perp$ because $C'h=\mu Ch$ and (7) holds. Moreover $C'-\mu C$ has rows on the single line $J\cap h^\perp$. Its kernel in $G$ has dimension at most two by §5, so its image is the full four-space of matrices with that row line. The pairs at $b=h$ give three independent vectors in the kernel of $(u,v)\mapsto v-\mu u$, and evaluating at a $b$ detecting the row line gives all four quotient directions. This proves the assertion in both cases.

Use coordinatewise multiplication $*$, and put

$$
I=\operatorname{supp}w(G),\qquad
       \Phi(s)=(a^t s,a^t Ts)\in L^*\oplus L^*,\qquad s\in\mathbb C^{38}.
$$

For $d<6$ one has

$$
\operatorname{rank}\Phi|_{\mathbb C^I}\ge26,\qquad
             \operatorname{rank}\Phi\ge27.                         \tag{8}
$$


Indeed, $\Phi(w(C)*V(B))$ gives $(CB^t,C'B^t)$ modulo $S\oplus S$. By taking rank-one $B$ the image on $I$ contains the projection of $D'\otimes K$. The kernel of that projection consists of $(S_1,S_2)\in S^2$ with $p^t S_1=x^t S_2$. Its dimension is four minus the rank in (5), hence at most two. This proves the first estimate. Any annihilator $(M_2,-M_1)\in L^2$ of the full image must annihilate $D'\otimes K$. Thus $M_2=p z^t,\ M_1=x z^t$ for some $z\in K^*$, and $a(M_2)=T a(M_1)$. For every input pair, (1) gives

$$
p z^t B=M_2B=M_1B'=x z^t B'.
$$

Independence of $p,x$ and the column span $Y$ proved in §3.1 imply $z\in\langle y\rangle$, proving the second estimate.

## 7. Five independent single-group tests are necessary

Suppose $d\le4$. The space $G_2=\{C\in G:C'\in G\}$ has dimension five by (7). Its support equals $I$. Otherwise a coordinate nonzero on $w(G)$ would cut out exactly $w(G_2)$ there. Since $T$ is diagonal it would preserve $w(G_2)$, giving at least five independent single-group tests.

Set $U=V(K\otimes H_0)$, of dimension eight. The dimension of $U+TU$ is at least twelve since at most four independent input pairs can have both row spaces in $H_0$ by (6). Choose $C\in G_2$ with $w(C)$ supported on all of $I$. Then

$$
w(C)*(U+TU)\subset \ker\Phi|_{\mathbb C^I} .
$$

Indeed $w(C)*TU=w(C')*U$, and each of $C,C',T_*C'$ has rows in $J$.

If $I$ is all labels, (8) gives $38\ge27+12$. Otherwise put $j=38-|I|>0$. Multiplication by $w(C)$ loses at most $j$ dimensions, so

$$
38-j\ge26+12-j .
$$

Equality is forced. Every missing coordinate vector belongs to $U+TU$, which is impossible. In fact, at any general flag, if $\mathbf e_i=V(B)+TV(\widetilde B)$, then

$$
a_i(X)\,W_i=x y^t B+p y^t\widetilde B .           \tag{9}
$$

The nonzero fixed matrix $W_i$ would have all its columns in $P$, contrary to §2 and the finite choice of labels. This proves $d\ge5$.

The two continuations [Independent rows](independent.md) and [Proportional rows](proportional.md) now exclude the two alternatives of (6). This completes the stated conditional exclusion.
