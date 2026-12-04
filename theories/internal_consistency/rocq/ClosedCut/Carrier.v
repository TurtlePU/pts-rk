(** Two definable stabilizers give a polynomially closed initial segment. *)
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Import Stabilizer.
From ClosedCut Require Laws.
Import FirstOrder FunctionalSyntax.
Local Abbreviation D L := (Virtual.test(base L)).
Local Abbreviation J L := (Virtual.test(additive L)).
Definition member L {n} (x:term n) := Virtual.test(carrier L)x.

Lemma underlying L {n} G (x:term n) : derives G(member L x)->derives G(D L x).
Proof. intro h;exact(original false _ _ _ (original true _ _ _ h)). Qed.
Lemma add_zero L {n} G (seed:Virtual.standard L) : @derives n G(J L zero).
Proof.
 apply build;[apply zero_at;assumption|intros m H r inc t T].
 eapply change_at;[apply eq_sym_rule;exact(Laws.apply_rule L H t t t t Laws.az T T T T)|exact T].
Qed.
Lemma add_succ L {n} G (x:term n) (cl:derives G(Virtual.closed(Laws.extend L)))
 (X:derives G(J L x)) : derives G(J L(successor x)).
Proof.
 apply build;[apply advance;[exact cl|exact(original false _ _ _ X)]|].
 intros m H r inc t T. pose proof(move _ _ _ _ _ _ inc X)as Y.
 pose proof(original false _ _ _ Y)as B.
 eapply change_at;[apply eq_sym_rule;exact(Laws.apply_rule L H t _ t t Laws.asuc T B T T)|].
 exact(advance L _ _ (closed_move L _ _ _ _ inc cl)(act false _ _ _ _ Y T)).
Qed.
Lemma add_sum L {n} G (x y:term n) (X:derives G(J L x))(Y:derives G(J L y)) :
 derives G(J L(addition x y)).
Proof.
 apply build;[exact(act false _ G x y Y(original false _ _ _ X))|].
 intros m H r inc t T. pose proof(move _ _ _ _ _ _ inc X)as A.
 pose proof(move _ _ _ _ _ _ inc Y)as B.
 eapply change_at;[apply eq_sym_rule;exact(Laws.apply_rule L H t _ _ t Laws.assocA T
     (original false _ _ _ A)(original false _ _ _ B) T)|].
 exact(act false _ _ _ _ B (act false _ _ _ _ A T)).
Qed.
Lemma add_down L {n} G (y x:term n) (Y:derives G(J L y))(le:derives G(less_equal x y)) :
 derives G(J L x).
Proof.
 pose proof(Virtual.down _ G y x (original false _ _ _ Y)le)as X.
 apply build;[exact X|]. intros m H r inc t T.
 pose proof(move (base L) _ _ _ _ _ inc X)as A. pose proof(move _ _ _ _ _ _ inc Y)as B.
 apply(Virtual.down _ _ _ _ (act false _ _ _ _ B T)).
 exact(implication_elim _ _ _ _ (Laws.apply_rule L H t _ _ t Laws.monoA T A (original false _ _ _ B)T)
    (Moves.proof _ _ le _ _ _ inc)).
Qed.
Theorem zero_member L {n} G (seed:Virtual.standard L) : @derives n G(member L zero).
Proof.
 apply build;[apply add_zero;assumption|intros m H r inc t T].
 pose proof(original false _ _ _ T)as A.
 eapply change_at;[apply eq_sym_rule;exact(Laws.apply_rule L H t t t t Laws.mz A A A A)|].
 apply add_zero;exact seed.
Qed.
Theorem succ_member L {n} G (x:term n) (cl:derives G(Virtual.closed(Laws.extend L)))
 (X:derives G(member L x)) : derives G(member L(successor x)).
Proof.
 apply build;[apply add_succ;[exact cl|exact(original true _ _ _ X)]|].
 intros m H r inc t T. pose proof(move (carrier L) _ _ _ _ _ inc X)as Y.
 pose proof(original false _ _ _ T)as A.
 eapply change_at;[apply eq_sym_rule;exact(Laws.apply_rule L H t _ t t Laws.msuc A (underlying L _ _ Y) A A)|].
 exact(add_sum L H _ _ (act true _ _ _ _ Y T)T).
Qed.
Theorem add_member L {n} G (x y:term n)(X:derives G(member L x))(Y:derives G(member L y)) :
 derives G(member L(addition x y)).
Proof.
 apply build;[exact(add_sum L _ _ _ (original true _ _ _ X)(original true _ _ _ Y))|].
 intros m H r inc t T. pose proof(move (carrier L) _ _ _ _ _ inc X)as A.
 pose proof(move (carrier L) _ _ _ _ _ inc Y)as B. pose proof(original false _ _ _ T)as F.
 eapply change_at;[apply eq_sym_rule;exact(Laws.apply_rule L H t _ _ t Laws.distr F
  (underlying L _ _ A)(underlying L _ _ B) F)|].
 exact(add_sum L H _ _ (act true _ _ _ _ A T)(act true _ _ _ _ B T)).
Qed.
Theorem mul_member L {n} G (x y:term n)(X:derives G(member L x))(Y:derives G(member L y)) :
 derives G(member L(multiplication x y)).
Proof.
 apply build;[exact(act true _ _ _ _ Y (original true _ _ _ X))|].
 intros m H r inc t T. pose proof(move (carrier L) _ _ _ _ _ inc X)as A.
 pose proof(move (carrier L) _ _ _ _ _ inc Y)as B. pose proof(original false _ _ _ T)as F.
 eapply change_at;[apply eq_sym_rule;exact(Laws.apply_rule L H t _ _ t Laws.assocM F
   (underlying L _ _ A)(underlying L _ _ B)F)|].
 exact(act true _ _ _ _ B (act true _ _ _ _ A T)).
Qed.
Theorem downward L {n} G (y x:term n)(Y:derives G(member L y))(le:derives G(less_equal x y)) :
 derives G(member L x).
Proof.
 pose proof(add_down L _ _ _ (original true _ _ _ Y)le)as X.
 apply build;[exact X|]. intros m H r inc t T. pose proof(move (additive L) _ _ _ _ _ inc X)as A.
 pose proof(move (carrier L) _ _ _ _ _ inc Y)as B. pose proof(original false _ _ _ T)as F.
 apply(add_down L _ _ _ (act true _ _ _ _ B T)).
 exact(implication_elim _ _ _ _ (Laws.apply_rule L H t _ _ t Laws.monoM F (original false _ _ _ A)
    (underlying L _ _ B)F)(Moves.proof _ _ le _ _ _ inc)).
Qed.
Theorem numeral_member L {n} G (seed:Virtual.standard L) (cl:@derives n G(Virtual.closed(Laws.extend L))) i :
 derives G(member L(numeral i)).
Proof. induction i;[apply zero_member;exact seed|apply succ_member;assumption]. Qed.
Print Assumptions downward.
Print Assumptions numeral_member.
Print Assumptions add_member.
Print Assumptions mul_member.
