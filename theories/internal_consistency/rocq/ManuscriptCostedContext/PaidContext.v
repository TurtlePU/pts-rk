(** Price an action on its old witness. The fixed receiver pays for changed
    subwitnesses using one structural ceiling for the contextual walk. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import Envelope.
From ManuscriptObserverWindow Require CostWindow AcceptedWindow.
From ManuscriptCostedContext Require BoundedPair PairedNodes WindowWrite Quadratic.
From PTSrk.FiniteObservations Require ArithmeticEnvelope.
From ObserverExpansion Require Rows.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation price:=ArithmeticEnvelope.price.
Local Abbreviation cell:=(binary GExtend).
Definition ready R m X O Y K z N:=And(ObservationProgram.model X R m O)
 (And(CostProgram.model Y K)(And(Le(ArithmeticTermTowerBounds.iterate 500(AcceptedWindow.fields z(price N)))X)
 (Le(CostWindow.width(price N))Y))).
Lemma ready_ren R m X O Y K z N f:rename_formula f(ready R m X O Y K z N)=
 ready(rn f R)(rn f m)(rn f X)(rn f O)(rn f Y)(rn f K)(rn f z)(rn f N).
Proof. unfold ready;cbn[rename_formula];rewrite ArgumentSelection.model_rename,CostProgram.model_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma ready_sub R m X O Y K z N f:subst_formula f(ready R m X O Y K z N)=
 ready(subst_term f R)(subst_term f m)(subst_term f X)(subst_term f O)(subst_term f Y)(subst_term f K)(subst_term f z)(subst_term f N).
Proof. unfold ready;cbn[subst_formula];unfold ObservationProgram.model;rewrite ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution.relative_operator_subst,Payment.model_sub,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma shape_ren G J f z xs (move:mv G J f)(F:Rows.fits G z xs):Rows.fits J(rn f z)(map(rn f)xs).
Proof. induction xs;[exact tt|split;[exact(move _ (fst F))|exact(IHxs(snd F))]]. Qed.
Local Ltac basis M:=
 first[exact(and_left _ _ _ M)|exact(and_left _ _ _(and_right _ _ _ M))|
 exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ M)))|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ M)))].
Local Ltac tidy H:=repeat first[rewrite ready_ren in H|rewrite BoundedPair.result_ren in H|rewrite BoundedPair.accepted_ren in H|
 rewrite ArithmeticBinaryConstructors.binary_rename in H|rewrite ArithmeticCallSyntax.pair_rename in H|rewrite ArithmeticArgumentPruning.unary_rename in H].
Local Ltac target:=rewrite BoundedPair.result_ren;repeat first[rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticCallSyntax.pair_rename].
Local Ltac carry mv H:=let s:=fresh in pose proof(mv _ H) as s;clear H;rename s into H;tidy H.
Lemma lambda G R m X O Y K z N a E A b xs q x p h (M:derives G(ready R m X O Y K z N))
 (shape:Rows.fits G z[a;E;A;b])(F:derives G(ask K Y(fm false xs x)))
 (body:derives G(BoundedPair.result X O Y K true a(cell E xs)b q p h))
 (cap:derives G(Le(Add(mass_arrow x p)h)N)):
 derives G(BoundedPair.result X O Y K true a E(binary TLam A b)(pair_term xs q)(mass_arrow x p)(Add(mass_arrow x p)h)).
Proof.
 eapply BoundedPair.view;[exact body|]. intros J f d j move child cost;target;tidy child;carry move M.
 pose proof(shape_ren _ _ _ _ _ move shape) as fs.
 pose proof(move _ F) as form;unfold ask,fm in form;cbn[fst snd] in form;rewrite fact_rename in form.
 pose proof(Quadratic.overhead J (mass_arrow(rn f x)(rn f p))(rn f h)j cost) as fee.
 eapply BoundedPair.put;[eapply(PairedNodes.lambda J (rn f R)(rn f m) _ _ _ _ (rn f z)(price(rn f N)));
 [basis M|basis M|basis M|basis M|exact fs|exact form|exact child|]|exact fee].
 eapply transitive;[exact fee|apply Quadratic.monotone;exact(move _ cap)].
Qed.
Lemma nil G R m X O Y K z N a E t (M:derives G(ready R m X O Y K z N))(shape:Rows.fits G z[a;E;t]):
 derives G(BoundedPair.result X O Y K false a E t(atom GEmpty)Zero Zero).
Proof. eapply BoundedPair.put;[eapply(PairedNodes.nil _ R m _ _ _ _ z(price N));[basis M|basis M|basis M|basis M|exact shape]|apply zero]. Qed.
Lemma cons G R m X O Y K z N a E t q xs v x h j (M:derives G(ready R m X O Y K z N))
 (shape:Rows.fits G z[a;E;t])(head:derives G(BoundedPair.result X O Y K true a E t q v h))
 (tail:derives G(BoundedPair.result X O Y K false a E t xs x j))(cap:derives G(Le(Add h j)N)):
 derives G(BoundedPair.result X O Y K false a E t(pair_term q xs)(Add v x)(Add h j)).
Proof.
 eapply BoundedPair.view;[exact head|]. intros J f d u move left lh;target;carry move tail;carry move M.
 pose proof(shape_ren _ _ _ _ _ move shape) as fs;pose proof(move _ cap) as bound.
 eapply BoundedPair.view;[exact tail|]. intros S g ds w lift right rh;target;carry lift M;carry lift left.
 pose proof(shape_ren _ _ _ _ _ lift fs) as fs2.
 pose proof(Quadratic.combine S (rn g(rn f h))(rn g(rn f j))(rn g u)w(lift _ lh)rh) as fee.
 eapply BoundedPair.put;[eapply(PairedNodes.cons S (rn g(rn f R))(rn g(rn f m)) _ _ _ _ (rn g(rn f z))(price(rn g(rn f N))));
 [basis M|basis M|basis M|basis M|exact fs2|exact left|exact right|]|exact fee].
 eapply transitive;[exact fee|apply Quadratic.monotone;exact(lift _ bound)].
Qed.
Lemma application G R m X O Y K z N a E f u xs q x p h j (M:derives G(ready R m X O Y K z N))
 (shape:Rows.fits G z[a;E;f;u])(F:derives G(ask K Y(fm true q p)))
 (head:derives G(BoundedPair.result X O Y K true a E f(pair_term xs q)(mass_arrow x p)h))
 (tail:derives G(BoundedPair.result X O Y K false a E u xs x j))(cap:derives G(Le(cost_app p h j)N)):
 derives G(BoundedPair.result X O Y K true a E(binary TApp f u)q p(cost_app p h j)).
Proof.
 eapply BoundedPair.view;[exact head|]. intros J g d v move left lh;target;tidy left;carry move tail;carry move M.
 pose proof(shape_ren _ _ _ _ _ move shape) as fs;pose proof(move _ cap) as bound.
 pose proof(move _ F) as mass;unfold ask,fm in mass;cbn[fst snd] in mass;rewrite fact_rename in mass.
 eapply BoundedPair.view;[exact tail|]. intros S s ds w lift right rh;target;carry lift M;carry lift left.
 pose proof(lift _ mass) as form;rewrite fact_rename in form.
 pose proof(shape_ren _ _ _ _ _ lift fs) as fs2.
 pose proof(Quadratic.combine S (rn s(rn g h))(rn s(rn g j))(rn s v)w(lift _ lh)rh) as lr.
 pose proof(Quadratic.overhead S (rn s(rn g p)) _ _ lr) as fee.
 eapply BoundedPair.put;[eapply(PairedNodes.application S (rn s(rn g R))(rn s(rn g m)) _ _ _ _ (rn s(rn g z))(price(rn s(rn g N))));
 [basis M|basis M|basis M|basis M|exact fs2|exact form|exact left|exact right|]|exact fee].
 eapply transitive;[exact fee|apply Quadratic.monotone;exact(lift _ bound)].
Qed.
Print Assumptions lambda.
Print Assumptions application.
Print Assumptions cons.
