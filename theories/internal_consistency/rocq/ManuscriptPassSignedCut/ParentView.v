(** Project both accepted substitutions across one contextual parent.
    The edited child sees a single replacement, including below binders.
    Both copies of the unaffected sibling have the same substituted wire. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticEquality
  ArithmeticSubstitutionBinaryConstructors ArithmeticFactTransport ArithmeticSourceStageSelection ArithmeticSubstitutionFunctionality.
From ManuscriptErasureSubstitute Require FullNodes AnswerViews RawWrites.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation sub := RawWrites.sub.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation link q W R u v := (ArithmeticSubstitutionBinaryConstructors.link q R (Succ W) u v).
Definition choose (left:bool) (a b:term) := if left then a else b.
Definition node_at q side x s := binary (tag q) (choose side x s) (choose side s x).
Definition index_at q side k := choose side k (next q k).
Lemma node_ren q side x s f : rn f (node_at q side x s) = node_at q side (rn f x) (rn f s).
Proof. destruct side;apply binary_rename. Qed.
Lemma index_ren q side k f : rn f (index_at q side k) = index_at q side (rn f k).
Proof. destruct q,side;reflexivity. Qed.
Lemma choose_ren side a b f : rn f (choose side a b) = choose side (rn f a) (rn f b).
Proof. destruct side;reflexivity. Qed.

Record view G q side W R k u s fixed out s' fixed' lift := {
  root : derives G (Eq out (node_at q side s' fixed'));
  raised : derives G (link q W R u lift);
  moving : derives G (sub W R (index_at q side k) (choose side u lift) s s');
  still : derives G (sub W R (index_at q (negb side) k) (choose (negb side) u lift) fixed fixed')
}.
Arguments root {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments raised {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments moving {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments still {_ _ _ _ _ _ _ _ _ _ _ _ _}.

Lemma open_one G q side W R k u s fixed out Z (m:derives G (raw W R))
  (p:derives G (sub W R k u (node_at q side s fixed) out))
  (use:forall J f x c l, moves G J f ->
   view J q side (rn f W) (rn f R) (rn f k) (rn f u) (rn f s) (rn f fixed) (rn f out) x c l ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
  destruct side.
  - eapply (FullNodes.inspect G q W R k u s fixed out Z m p);intros J f x c l mv a h b d.
    exact (use J f x c l mv (Build_view _ _ true _ _ _ _ _ _ _ _ _ _ a h b d)).
  - eapply (FullNodes.inspect G q W R k u fixed s out Z m p);intros J f c x l mv a h b d.
    exact (use J f x c l mv (Build_view _ _ false _ _ _ _ _ _ _ _ _ _ a h d b)).
Qed.

Lemma carry G J f q side W R k u s fixed out x c l (mv:moves G J f)
  (p:view G q side W R k u s fixed out x c l):
  view J q side (rn f W) (rn f R) (rn f k) (rn f u) (rn f s) (rn f fixed) (rn f out) (rn f x) (rn f c) (rn f l).
Proof.
  constructor.
  - pose proof (mv _ (root p)) as e;cbn [rename_formula] in e;rewrite node_ren in e;exact e.
  - pose proof (mv _ (raised p)) as e;rewrite ArithmeticSubstitutionBinaryConstructors.link_rename in e;exact e.
  - pose proof (mv _ (moving p)) as e;rewrite AnswerViews.sub_ren,index_ren,choose_ren in e;exact e.
  - pose proof (mv _ (still p)) as e;rewrite AnswerViews.sub_ren,index_ren,choose_ren in e;exact e.
Qed.
Lemma replace_operand G W R k u v s t (uv:derives G (Eq u v)) (r:derives G (sub W R k u s t)) :
  derives G (sub W R k v s t).
Proof. eapply ArithmeticFactTransport.transport;[|exact r];exact (eq_reflexivity _ _,(uv,(eq_reflexivity _ _,(eq_reflexivity _ _,tt)))). Qed.
Lemma choose_equal G side u l j (e:derives G (Eq l j)) : derives G (Eq (choose side u l) (choose side u j)).
Proof. destruct side;[apply eq_reflexivity|exact e]. Qed.
Lemma sibling_equal G q side x c d (e:derives G (Eq c d)) : derives G (Eq (node_at q side x c) (node_at q side x d)).
Proof. destruct side;apply binary_equal;first [exact e|apply eq_reflexivity]. Qed.
Lemma align G q side W R k u s t fixed out last x c l y d j
  (m:derives G (raw W R))
  (p:view G q side W R k u s fixed out x c l)
  (r:view G q side W R k u t fixed last y d j) : view G q side W R k u t fixed last y c l.
Proof.
  pose (eq:=ArithmeticSubstitutionBinaryConstructors.link_unique _ q _ _ _ _ _ m (raised r) (raised p)).
  pose (fixed2:=replace_operand _ _ _ _ _ _ _ _ (choose_equal _ (negb side) u _ _ eq) (still r)).
  pose (same:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _ m fixed2 (still p)).
  constructor;[eapply transitivity;[exact (root r)|apply sibling_equal,same]|exact (raised p)|
    exact (replace_operand _ _ _ _ _ _ _ _ (choose_equal _ side u _ _ eq) (moving r))|exact (still p)].
Qed.
Theorem both G q side W R k u s t fixed x y Z (m:derives G (raw W R))
 (a:derives G (sub W R k u (node_at q side s fixed) x))
 (b:derives G (sub W R k u (node_at q side t fixed) y))
 (use:forall J f p r c l, moves G J f ->
  view J q side (rn f W) (rn f R) (rn f k) (rn f u) (rn f s) (rn f fixed) (rn f x) p c l ->
  view J q side (rn f W) (rn f R) (rn f k) (rn f u) (rn f t) (rn f fixed) (rn f y) r c l ->
  derives J (rename_formula f Z)) : derives G Z.
Proof.
  eapply (open_one G q side W R k u s fixed x Z m a);intros J f p c l mv first.
  pose proof (mv _ b) as sub2;rewrite AnswerViews.sub_ren,node_ren in sub2.
  pose proof (mv _ m) as mod2;rewrite model_rename in mod2.
  eapply (open_one J q side _ _ _ _ _ _ _ _ mod2 sub2);intros I g r d j mg other.
  pose proof (carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg first) as one.
  pose proof (mg _ mod2) as mod3;rewrite model_rename in mod3.
  pose proof (align _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mod3 one other) as two.
  rewrite ArithmeticDomainSyntax.rename_formula_comp.
  rewrite !rename_term_comp in one,two.
  exact (use I (fun i=>g (f i)) (rn g p) r (rn g c) (rn g l)
    (ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg) one two).
Qed.
Print Assumptions both.
