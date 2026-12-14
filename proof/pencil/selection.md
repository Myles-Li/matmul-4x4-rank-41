# Selecting a pencil in a forty-term formula

We use exact complex formulas for the four-by-four multiplication tensor. Each of the three linear forms in a term is called a read. Labels are counted with their multiplicities. All forty terms are assumed nonzero. Use the pairing of an output with a test, so cyclic permutation and transposition allow us to choose any one of the three slots and either index of its matrices.

For one slot, a pencil means a two-dimensional space $S=\langle A,N\rangle$ of coefficient matrices. We call it eligible if every nonzero member has rank at least two, at least one member has rank at least three, and either its combined column or its combined row support has dimension four. The last condition permits choosing the orientation with full column support. We prove that in each slot we can take $A,N$ from the original reads. Later we will use geometric arguments that apply even when one of these generators is auxiliary.

The estimates used here are proved in the [rectangular appendix](../rectangles/rectangle-bounds.md), with its [source catalogue](../rectangles/sources.md).

## 1. Ranks and support planes

In cyclic coordinates write the decomposition as

$$
\operatorname{tr}(MBC)=
        \sum_i\operatorname{tr}(U_i M)\operatorname{tr}(V_i B)
                          \operatorname{tr}(W_i C).
$$

Flatten the coefficients of $M_{ab}B_{cd}C_{ef}$ with row index $(b,e,f)$ and column index $(c,d,a)$. The target gives the identity on 64 coordinates. Term $i$ has rank $\operatorname{rank}U_i$, so the sum of the ranks in each slot is at least 64. For rectangular multiplication the same sum is at least the product of the three sizes. For a formula restricted to a first matrix space $L$, the second and output rank sums are each at least $4\dim L$. For the second, flatten by the dual of $L$ together with the outer index of the second read, against the other three indices. The target has rank $4\dim L$ because the individual entries span $L^*$. The output version interchanges the second slot with the test.

Factor $U_i=L_i R_i$ through its rank, and put $E=\sum_i\operatorname{rank}U_i-64$. The flattening factors as $FG=I_{64}$, where the $i$th column block of $F$ has entries $L_i(b,t)W_i(f,e)$, and the corresponding row block of $G$ has entries $R_i(t,a)V_i(d,c)$. Thus

$$
(GF)_{ij}=R_i W_j V_i L_j,\qquad
                          \operatorname{rank}(I-GF)=E.
$$

For invertible $U_i$ take $L_i=I_4$. Restrict the defect to those indices and multiply row block $i$ by $y^t U_i^{-1}$, column block $j$ by $x$. This gives a diagonal with entries $y^t U_i^{-1}x$ minus the matrix with entries $y^t W_j V_i x$. The diagonal is invertible at general $x,y$, and the second matrix has rank at most four. The number of invertible coefficients is at most $4+E$.

If $E=0$ we have $U_i W_j V_i U_j=\delta_{ij}U_i$. For rank-three $U_i$ the self identity gives rank at least three for $V_i,W_i$ and $\ker V_i\cap\operatorname{im}U_i=0$. For distinct rank-three indices $i,j$ all four factors of the zero product have rank exactly three and $V_i U_j$ has rank two. This follows by the rank inequality for compositions. Hence $\ker V_i\subset\operatorname{im} U_j$ for every such $j\ne i$. If at least two such indices exist, generators of the lines $\ker V_i$ are independent since $\operatorname{im}U_i$ contains every one except its own. Thus there are at most four rank-three indices at equality.

The rectangular appendix gives at most eight coefficients on a support plane and at most eighteen on a hyperplane. We also need at most seven rank-two coefficients on a support plane. Suppose eight are present, moved by symmetry to the inner two-plane of the first input in

$$
MB=M_1B_1+M_2B_2 .
$$

If the other 32 second reads have rank $d$ on $B_1$, the unused $B_1$ at $M_1=0$ cancels $d$ terms. Rank 26 on the complementary block gives $d\le6$. The chosen eight therefore compute the product on a space of dimension at least two of matrices $B_1$ with the other second reads zero. Its total column and row supports have dimensions $p,q\le2$, since at least $4p$ first directions and $4q$ outputs are needed.

* If $p=1$, we have $q=2$. The eight outputs are independent. All eight first reads must vanish on the matrices killing that column, by evaluating at a second input detecting all eight reads. This contradicts rank two.
* If $q=1$, we have $p=2$. All eight first reads are independent. Isolating them in turn puts all eight outputs on one line, contrary to the line cap.
* If $p=q=2$, the resulting square two-by-two matrix space contains an invertible $B_0$, since a linear space of rank at most one has a common row or column line by the minors of sums. Take $B_1'$ independent of $B_0$. The product at $B_0$ is an isomorphism on eight coordinates. In the basis of first reads, right multiplication by $B_1' B_0^{-1}$ is diagonal, by comparison of the two evaluations. A first coefficient of full column rank would then force that two-by-two matrix to be scalar. This is impossible.

## 2. A common rank-one correction

Now write a first coefficient $A_i=U_i^t$, paired entrywise with $M$. Fix $u\ne0$ and a matrix $A$ of rank at least two modulo the column line $u$. Suppose $h$ first coefficients of rank at least two lie in
$\mathbb C A+u\otimes\mathbb C^4$. We claim $h\le9$.

Use the irreducible family $x\in u^\perp,\ x^t A y=0$ of rank-one first inputs. The projected normal has rank at least two, so the two projections dominate $\mathbb P(u^\perp)$ and $\mathbb P^3_y$. At general points their differentials have ranks two and three by the single differentiated equation in these spaces. Let $t\ge h$ count the terms vanishing identically there. Let $\ell$ be the dimension missing from the span of the remaining output coefficients. This span contains $u^\perp\otimes\mathbb C^4$, so the missing tests are $u\otimes J$ for a space $J$ of rows of dimension $\ell$. Only the $t$ terms compute $u^t M B v$ for $v\in J$ in the unrestricted formula. Hence $t\ge4\ell$.

In the notation of the rectangular appendix §2 the tangent quotient has dimension
$k=40-t-(16-\ell)-12$. Indeed the second reads on the active terms are injective by dominance at $y$. Two general tangents vary independently on both sides. The rank-eight alternating identity of that section gives $k\ge4$, or $t-\ell\le8$. This argument permits deficient output rank, because the two representatives and the pairing only require the equations on the family and their first derivatives. Thus $t\le10$.

If $h=10$, then $t=10,\ \ell=2$, and every vanished first coefficient has the form $c_i A+u w_i^t$ with $c_i\ne0$. The ten evaluations $\phi_i(v)=u^t W_i v$ distinguish $J$, since the unrestricted formula computes $u^t M Bv$. Choose $M$ such that $u^t M=0,\ \langle A,M\rangle=1$, possible by the projected rank. At this $M$ the vectors $(c_i\phi_i(v))_i$ give two independent relations on the ten second reads. Their span has dimension at most eight and must contain the full eight-space of readings of $B|_J$. All ten original second coefficients would then have support on a plane. This contradicts the eight-label bound. Transposition gives the same assertion for a common row correction.

## 3. Existence by maximum coefficient rank

Call a coefficient high if it has rank at least two. Suppose no pair in the chosen slot is eligible.

**Maximum four.** Fix an invertible $A$. Every nonproportional high coefficient can be scaled to $A+u_i v_i^t$, since its pencil with $A$ must contain a rank-one member. If two corrections share neither line, their difference has rank two and any combination with a nonzero coefficient on $A$ has rank at least two. Moreover the corrected matrices have no common left kernel, since for a vector in that kernel the corresponding row of $A$ must lie in both row lines. This gives an eligible pair. Hence all corrections share a row or a column line, by comparing any two differing on one side with every other. By §2 there are at most nine high coefficients. Let $h$ count them and $j$ count the invertibles. Every high coefficient has rank three or four, so $E=40+2h+j-64$. The bound $j\le4+E$ gives $h\ge10$, a contradiction.

**Maximum three.** Two rank-three coefficients must have the same column space or the same row space. Otherwise their supports are both full in combination, and a rank-one correction changing both three-spaces raises rank to four. Every rank-two coefficient has both supports contained in those of every rank-three coefficient. Indeed a rank-one correction lowering the rank has both factors inside the old supports, as seen by projecting off an outside factor. All rank-three coefficients must share one side, by comparing two differing on the other side with the remaining coefficients. Orient it as the column space.

If all high coefficients are in one three-by-three block, then in the flattening in §1 they vanish on sixteen rows and sixteen columns. The union of these two sets of indices has size 28. On this principal block the sum of the high terms has square zero, being supported in the block from one set difference to the other. Hence at least 28 rank-one terms are needed. The rank sum forces exactly 28 rank-one terms and twelve rank-three terms with $E=0$, contrary to §1.

Otherwise take rank-three coefficients $A,B$ with distinct row spaces $Q,Q_B$. Normalize $B=A+uv^t$, where $v$ is in neither row space. Every other rank-three coefficient can be scaled to $A+uw^t$ or $A+p v^t$. Indeed for row space $Q$ compare with $B$ by a rank-one correction and project the row factors modulo $Q$. This forces the correction column to be along $u$. The case of $Q_B$ follows by swapping. For a third row space use $C=A+p w^t$ and choose a nonzero $\lambda$ with $B-\lambda C$ of rank one. If $\lambda\ne1$, expressing $(1-\lambda)A$ as the sum of three rank-one matrices would force all three row factors into $Q$, impossible for $v$. Hence $\lambda=1$, giving a common factor.

These two types of corrections cannot coexist with both pairs of factors independent. For $C=A+uw^t,\ D=A+p v^t$, with $u,p$ independent and $v,w$ independent, the row space of $D$ misses $v$ by the same argument as for $B$. If it were also the row space of $C$, projecting modulo it would equate two corrections with independent columns and one nonzero projected row. For different row spaces the preceding rank-three argument forces $C-D$ to have rank one, whereas it has rank two.

If there are no rank-two coefficients, §2 bounds the number of rank-three coefficients by nine, whereas at least twelve are needed. Otherwise their common two-dimensional row support must be contained in every rank-three row space. In the $A+p_i v^t$ description this forces the $p_i$ to span at most a line. In fact, in bases giving $A$ the three rows of $[I_3\mid0]$ and $v$ the fourth coordinate, the intersection of the new row spaces and $Q$ has dimension $3-\dim\langle p_i\rangle$. Thus we may use the $A+u w_i^t$ description. Modulo $u$ the remaining two rows are fixed, and their span is precisely the common row plane of the rank-two coefficients.

Select all the rank-two terms, $t>0$ of them, using that plane as the first inner block. The outside second reads are injective on the corresponding eight-space of second inputs. Otherwise only these $t$ terms would have to compute multiplication by a fixed nonzero second input, yet their first coefficients are in a common proper column subspace, so miss some needed first variation. Use the eight free second directions to remove eight outside terms on the complementary inner block. There every remaining first coefficient has rank at most one. This contradicts the rectangular rank sum $32>40-t-8$.

**Maximum two.** There must be at least 24 rank-two coefficients. Write their column and row planes as $P_i,Q_i$. If two column planes are complementary, the row planes must agree. Otherwise every mixed combination has rank equal to the dimension of the sum of the row planes, giving eligibility. The same holds with the sides exchanged.

Pairwise incident planes in dimension four have a common line or lie in a hyperplane. To see this take two distinct members. A third outside their sum must contain their common line and then all members inside the sum must contain it as well. A common hyperplane contradicts the cap of eighteen. A common line would leave every projected rank at most one on quotienting by that line, contrary to the rectangular rank sum of 48.

Take complementary $P_1,P_2$, with common row plane $Q$. Outside this row group there are at least seventeen rank-two terms, with column planes $a_i\oplus b_i$ where $a_i,b_i$ are lines in the two planes. If there is no pair differing on both sides, these column planes share a line. Projecting off that line gives rank sum at most $40+7<48$, by the seven-label bound for rank-two terms on $Q$. Otherwise take such a pair. Its common row plane is $Q'$. Outside $Q,Q'$ all column planes must use one of the two crossed line pairs to meet both planes. If only one occurs they share a column plane. If both occur the crossed planes are complementary, hence all these terms share a row plane. Three plane conditions now contain every rank-two term, impossible since $3\cdot7<24$.

Maximum rank one contradicts the rank sum immediately. This proves the selection assertion.

## 4. Incidence and inactive labels

For an eligible pencil consider $x^t A y=x^t N y=0$ in $\mathbb P^3\times\mathbb P^3$. The locus where $Ay,Ny$ are dependent is contained in a family of projective kernels of dimension at most one in total. Indeed the general member has rank at least three and only finitely many members have rank two. Where both values vanish there is at most one projective point $y$. Thus the exceptional part of the incidence has dimension at most $\max(1+2,0+3)=3$. On the general open set of $y$'s the fiber is a projective line, forming an irreducible four-dimensional family by elimination on a nonzero minor. Every component of the two-equation incidence has dimension at least four, so this family is dense in the whole incidence. By transposition both projections dominate and have surjective differentials at general flags.

If $x^t C y$ vanishes identically, write $Cy=a(y)Ay+b(y)Ny$ at general $y$. Solving on any nonzero two-minor shows the two degree-zero rational coefficients have no poles. A nonconstant irreducible denominator would divide every minor and give a surface of exceptional $y$'s. Hence both coefficients are constant and $C\in S$. The inactive labels at a general flag are exactly the original first coefficients in $S$. All of them vanish on $L=S^\perp$, so the remaining formula computes multiplication everywhere on $L$.

The incidence proof and all arguments in the following notes prior to the final splitting step use only the geometric pencil, the restricted formula and the counts on the original forty terms. They allow inactive reads spanning a single line.
