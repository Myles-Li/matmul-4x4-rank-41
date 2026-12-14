# Choosing disjoint pivots

We record the linear case of the matroid union criterion, with an elementary proof. Let $a_i\in A,\ b_i\in B$ be two lists of vectors indexed by the same finite set $E$ of size $n$, over $\mathbb C$. Write $r_A(S),r_B(S)$ for the dimensions of the two spans on $S$. There are disjoint sets of indices giving $p$ independent $a_i$'s and $q$ independent $b_i$'s if and only if

$$
|T|+\min(p,r_A(E\setminus T))+\min(q,r_B(E\setminus T))
                       \ \ge\ p+q\qquad(T\subset E).
$$

Necessity follows by counting the selected indices inside and outside $T$.

First recall the linear form of Rado's independent transversal theorem. From subspaces $U_i$ one can select one vector in each, all independent, provided that $\dim\sum_{i\in S}U_i\ge|S|$ for every $S$. Induct on the number of indices, the cases of zero or one being immediate. If equality holds for a nonempty proper $S$, select on $S$ by induction and use the quotient by $\sum_{i\in S}U_i$ for the remaining indices. Their inequalities follow by adding $S$ before taking the quotient. If no such equality holds, select a nonzero vector from the last subspace and pass to the quotient by its line. Every nonempty set of remaining indices had at least one dimension to spare. Lifting the selected vectors completes the induction in either case.

Now assume the displayed criterion. Applying it to $T=E,\varnothing$ gives $n\ge p+q$ and $r_A(E)\ge p,\ r_B(E)\ge q$. Project the two lists to dimensions $p,q$ so that each subset rank becomes the minimum of its old rank and the target dimension. General projections do this simultaneously, since each of finitely many rank conditions holds on a nonempty open set. Write $a'_i,b'_i$ for the projections. Take a space $C$ of dimension $n-p-q$, and in the direct sum of the two targets and $C$ set

$$
U_i=\langle(a'_i,0,0),(0,b'_i,0)\rangle + (0,0,C).
$$

With $T=E\setminus S$, the criterion gives the transversal inequalities for all nonempty $S$. Expand the nonzero determinant of the selected vectors by multilinearity, splitting each vector into its three components. A nonzero summand chooses exactly $p$ components from the first factor and $q$ from the second, independently in each and at disjoint indices. This gives the required sets for the original lists.
