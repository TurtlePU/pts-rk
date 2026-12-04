(** The economic price follows the proof child and the literal stored
    sibling separately. Pi and lambda consume the actual binder Shift. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticSubstitutionFunctionality
 ArithmeticTermTowerBounds ArithmeticEquality ArithmeticShiftPolynomial ArithmeticCallBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedLift Require Profile.
From ManuscriptObservationCost Require Payment.
From ManuscriptSignedSubstitution Require Import Congruence.
From ManuscriptConversionSigned Require Branch Cost Request Ticket.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(RoundLogic.mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation limit:=Profile.limit.
Local Abbreviation Q:=Double.ceiling.
Local Definition depth (fn:bool) p n:=if fn then n else EquationProgram.inside p n.
Local Definition rebuild (fn:bool) p l s:=
 if fn then binary(EquationProgram.parent_tag p)l s else binary(EquationProgram.parent_tag p)s l.
Local Definition role (fn:bool) p:=if fn then EquationProgram.left p else EquationProgram.right p.
Local Definition registers (fn:bool) n c x y s:=
 if fn then regs[n;c;x;y;s] else regs[n;s;c;x;y].
Local Lemma depth_ren fn p n f:rn f(depth fn p n)=depth fn p(rn f n).
Proof. destruct fn,p;reflexivity. Qed.
Local Lemma rebuilt_ren fn p l s f:rn f(rebuild fn p l s)=rebuild fn p(rn f l)(rn f s).
Proof. destruct fn;apply binary_rename. Qed.
Local Lemma lifted G e p z u r (F:derives G(setup e))(link:derives G(linked e(node p)z u))(old:le G z(Q r)):
 le G u(Q(Succ r)).
Proof.
 destruct p;try exact(Nested.square _ _ _ _ old(ArithmeticShiftPolynomial.bound _ _ _ _ _ _(get _ _ cuts F)link)).
 eapply left_equality;[exact link|]. exact(transitive _ _ _ _ old(Double.bump 1 G r)).
Qed.
Local Lemma write G e fn p n x y s q d h j
 (F:derives G(setup e))(pred:derives G(Eq h(Succ j)))(space:le G(limit d h)(price e))
 (pn:le G n(e 6))(px:le G x(e 6))(py:le G y(e 6))(ps:le G s(e 6))
 (fixed:derives G(sc(e 8)(e 9)(depth(negb fn)p n)s))
 (edge:derives G(written e false(depth fn p n)q x y))(paid:le G q(limit(Succ d)j))(side:le G s(limit(Succ d)j)):
 derives G(Ticket.packet e false n(rebuild fn p x s)(rebuild fn p y s)d h).
Proof.
 pose(qfit:=transitive _ _ _ _ paid(transitive _ _ _ _ (Cost.room G d h j pred)space)).
 pose(b:=registers fn n q x y s).
 assert(fit:Workspace.small G b(price e)).
 { destruct fn;intros [|[|[|[|[|i]]]]];unfold b,registers,regs;cbn [nth];
   first[exact qfit|apply(Write.magnitude _ _ _ F);assumption|destruct i;apply zero]. }
 assert(kids:derives G(EquationRows.rows(e 11)(Succ(e 10))(EquationProgram.child(role fn p)b))).
 { destruct fn;exact(and_intro _ _ _ edge(eq_reflexivity _ _)). }
 assert(orig:derives G(EquationRows.rows(e 9)(Succ(e 8))(EquationProgram.syntax(role fn p)b))).
 { destruct fn;exact(and_intro _ _ _ fixed(eq_reflexivity _ _)). }
 pose(out:=fst(EquationStorage.store G(e 10)(e 9)(Succ(e 8))(e 11)(price e)(role fn p)b
   (get _ _ six F)fit(get _ _ signed_space F)kids orig)).
 destruct fn.
 - apply(Ticket.put G e false n(rebuild true p x s)(rebuild true p y s)d h (binary(EquationProgram.left_tag p)q s)out).
   exact(Cost.join G _ _ _ _ _ _ pred paid side).
 - apply(Ticket.put G e false n(rebuild false p x s)(rebuild false p y s)d h (binary(EquationProgram.right_tag p)s q)out).
   exact(Cost.join G _ _ _ _ _ _ pred side paid).
Qed.
Local Lemma join G e fn p n x y s d h j
 (F:derives G(setup e))(pred:derives G(Eq h(Succ j)))(space:le G(limit d h)(price e))
 (pn:le G n(e 6))(px:le G x(e 6))(py:le G y(e 6))(ps:le G s(e 6))
 (fixed:derives G(sc(e 8)(e 9)(depth(negb fn)p n)s))(side:le G s(limit(Succ d)j))
 (child:derives G(Ticket.packet e false(depth fn p n)x y(Succ d)j)):
 derives G(Ticket.packet e false n(rebuild fn p x s)(rebuild fn p y s)d h).
Proof.
 eapply(Ticket.read _ _ _ _ _ _ _ _ _ child);intros J f m q paid edge.
 rewrite Ticket.ren,!rebuilt_ren. rewrite depth_ren in edge.
 pose proof(m _ F)as M;rewrite setup_ren in M.
 pose proof(m _ fixed)as v;unfold sc in v;rewrite fact_rename in v;cbn [map rename_term]in v;rewrite depth_ren in v.
 pose proof(m _ space)as bill;unfold price in bill;cbn [rename_formula]in bill;rewrite ArithmeticTermTowerBounds.iterate_rename in bill.
 exact(write J(act f e)fn p(rn f n)(rn f x)(rn f y)(rn f s)q _ _ _ M(m _ pred)bill
   (m _ pn)(m _ px)(m _ py)(m _ ps)v edge paid(m _ side)).
Qed.

Local Ltac split_parts P link first second :=
 pose(link:=and_left _ _ _(and_right _ _ _ P));
 pose(first:=and_left _ _ _(and_right _ _ _(and_right _ _ _ P)));
 pose(second:=and_right _ _ _(and_right _ _ _(and_right _ _ _ P))).

Local Lemma left_at G e p a n k z x y l r s t u d h j
 (D:Branch.data G e(EquationProgram.left p)a)(E:derives G(Eq(a 0)(Succ n)))
 (A:derives G(active e n k z))(pred:derives G(Eq h(Succ j)))
 (priceZ:le G z(Q d))(space:le G(limit d h)(price e))
 (key:le G(a 1)(Q j))(sibling:le G(a 4)(Q j))
 (P:derives G(parts e(node p)k z(a 2)(a 4)x l r u))
 (T:derives G(parts e(node p)k z(a 3)(a 4)y s t u)):
 derives G(Ticket.packet e false n x y d h).
Proof.
 pose(F:=Branch.funded D);split_parts P link ll lr;split_parts T other rl rr.
 pose(asub:=enter _ _ _ _ _ _ _ F(Branch.old_depth _ _ _ _ _ D E)A link).
 pose(eq:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _(get _ _ cuts F)lr rr).
 pose(operand:=transitive _ _ _ _ priceZ(Double.bump 1 G d)).
 pose(fee:=and_intro _ _ _ operand(and_intro _ _ _ key(transitive _ _ _ _(Cost.room G d h j pred)space))).
 pose(child:=Branch.recursive G e(EquationProgram.left p)a 0 _ n k z l s (Succ d)j D eq_refl E A ll rl fee).
 pose(so:=Scopes.move _ _ _ _ (get _ _ old F)(and_left _ _ _(Branch.syntax D))).
 pose(si:=depth_eq _ _ _ _ _ _(under_eq _ p _ _ E)so).
 rewrite !next_eq in asub. pose proof lr as lr';change(derives G(cut e(next(node p)k)u(a 4)r))in lr';rewrite next_eq in lr'.
 pose(scoped:=after _ _ _ _ _ _ _ F asub si lr').
 pose(side:=Cut.accepted G(e 6)(e 7)_ u(a 4)r(Succ d)j(get _ _ cuts F)lr(lifted G e p z u d F link priceZ)sibling).
 pose(out:=join G e true p n l s r d h j F pred space(depth_in _ _ _ _ _ F A)
  (Payment.within _ _ _ _ _ 3 ll)(Payment.within _ _ _ _ _ 3 rl)(Payment.within _ _ _ _ _ 3 lr)
  scoped(transitive _ _ _ _ side(Cost.cut G(Succ d)j))child).
 pose(X:=and_left _ _ _ P);pose(Y:=and_left _ _ _ T);rewrite tag_eq in X,Y.
 eapply Ticket.endpoints;[exact(symmetry _ _ _ X)| |exact out].
 exact(transitivity _ _ _ _(binary_equal _ _ _ _ _ _(eq_reflexivity _ _)eq)(symmetry _ _ _ Y)).
Qed.

Local Lemma right_at G e p a n k z x y l r s t u d h j
 (D:Branch.data G e(EquationProgram.right p)a)(E:derives G(Eq(a 0)(Succ n)))
 (A:derives G(active e n k z))(pred:derives G(Eq h(Succ j)))
 (priceZ:le G z(Q d))(space:le G(limit d h)(price e))
 (sibling:le G(a 1)(Q j))(key:le G(a 2)(Q j))
 (P:derives G(parts e(node p)k z(a 1)(a 3)x l r u))
 (T:derives G(parts e(node p)k z(a 1)(a 4)y s t u)):
 derives G(Ticket.packet e false n x y d h).
Proof.
 pose(F:=Branch.funded D);split_parts P link ll lr;split_parts T other rl rr.
 pose(asub:=enter _ _ _ _ _ _ _ F(Branch.old_depth _ _ _ _ _ D E)A link).
 pose(eq:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _(get _ _ cuts F)ll rl).
 rewrite !next_eq in asub.
 pose proof lr as lr';pose proof rr as rr';change(derives G(cut e(next(node p)k)u(a 3)r))in lr';
 change(derives G(cut e(next(node p)k)u(a 4)t))in rr';rewrite next_eq in lr',rr'.
 pose(operand:=lifted G e p z u d F link priceZ).
 pose(fee:=and_intro _ _ _ operand(and_intro _ _ _ key(transitive _ _ _ _(Cost.room G d h j pred)space))).
 pose(child:=Branch.recursive G e(EquationProgram.right p)a 0 _(EquationProgram.inside p n)(EquationProgram.inside p k)u r t(Succ d)j
   D eq_refl(under_eq _ p _ _ E)asub lr' rr' fee).
 pose(so:=Scopes.move _ _ _ _ (get _ _ old F)(and_left _ _ _(Branch.syntax D))).
 pose(scoped:=after _ _ _ _ _ _ _ F A(depth_eq _ _ _ _ _ _ E so)ll).
 pose(side:=Cut.accepted G(e 6)(e 7)k z(a 1)l(Succ d)j(get _ _ cuts F)ll
  (transitive _ _ _ _ priceZ(Double.bump 1 G d))sibling).
 pose(out:=join G e false p n r t l d h j F pred space(depth_in _ _ _ _ _ F A)
  (Payment.within _ _ _ _ _ 3 lr)(Payment.within _ _ _ _ _ 3 rr)(Payment.within _ _ _ _ _ 3 ll)
  scoped(transitive _ _ _ _ side(Cost.cut G(Succ d)j))child).
 pose(X:=and_left _ _ _ P);pose(Y:=and_left _ _ _ T);rewrite tag_eq in X,Y.
 eapply Ticket.endpoints;[exact(symmetry _ _ _ X)| |exact out].
 exact(transitivity _ _ _ _(binary_equal _ _ _ _ _ _ eq(eq_reflexivity _ _))(symmetry _ _ _ Y)).
Qed.

Local Ltac descend p D E A L R fees pred first second use :=
 let F:=fresh in pose(F:=Branch.funded D);
 eapply(Halves.both _ _ (node p) _ _ _ _ _ _ _ _ _ F);
 [rewrite tag_eq;exact L|rewrite tag_eq;exact R|];
 intros J f m l r s t u P T;rewrite Ticket.ren;
 let activeJ:=fresh in pose proof(m _ A)as activeJ;rewrite active_ren in activeJ;
 let feesJ:=fresh in pose proof(m _ fees)as feesJ;rewrite Request.fees_ren in feesJ;
 exact(use J _ p _ _ _ _ _ _ l r s t u _ _ _ (Branch.copied _ _ _ _ _ _ m D)(m _ E)activeJ(m _ pred)
    (and_left _ _ _ feesJ)(and_right _ _ _(and_right _ _ _ feesJ))(m _ first)(m _ second)P T).

Theorem left_case p:Branch.branch(EquationProgram.left p).
Proof. intros G e a n k z x y d h j D E A L R fees pred [key side].
 descend p D E A L R fees pred key side left_at. Qed.
Theorem right_case p:Branch.branch(EquationProgram.right p).
Proof. intros G e a n k z x y d h j D E A L R fees pred [side key].
 descend p D E A L R fees pred side key right_at. Qed.

Print Assumptions left_case.
Print Assumptions right_case.
