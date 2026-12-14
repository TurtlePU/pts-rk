(** Price the actual PTS binder annotations with variables or numeral
    arguments. The template depends only on the arithmetic formula. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalTranslation.
From Pi1Limits Require Import GroundDegreeShape.
Import FirstOrder.
Unset Implicit Arguments.

Lemma substitution {k} (t:Term nat k):forall n (s:Fin k->Term nat n) c,
 (forall i,stamp(s i)<=c)->stamp(replace s t)<=stamp t+c.
Proof.
 induction t as[k i|k A ih B jb|k u|k A ih b jb|k f ih x jx];intros n s c cap;cbn [replace stamp].
 - lia.
 - assert(ext:forall i,stamp(transpose s i)<=c).
   { intro i;dependent elimination i as[fzero|fsucc i];[cbn;lia|].
     change(stamp(rename fsucc(s i))<=c);rewrite stamp_rename;apply cap. }
   specialize(ih n s c cap);specialize(jb _ _ _ ext);lia.
 - apply cap.
 - assert(ext:forall i,stamp(transpose s i)<=c).
   { intro i;dependent elimination i as[fzero|fsucc i];[cbn;lia|].
     change(stamp(rename fsucc(s i))<=c);rewrite stamp_rename;apply cap. }
   specialize(ih n s c cap);specialize(jb _ _ _ ext);lia.
 - specialize(ih n s c cap);specialize(jx n s c cap);lia.
Qed.
Definition template {k} (p:formula k):=translate_formula p (@var nat k).
Lemma instance {k n} (p:formula k)(env:Fin k->Term nat n):
 replace env(template p)=translate_formula p env.
Proof. unfold template;rewrite FunctionalTranslation.formula_replace;reflexivity. Qed.
Theorem annotation {k n} (p:formula k)(env:Fin k->Term nat n) c width
 (positive:1<=width)(bill:forall i,stamp(env i)<=c /\ nodes(env i)<=width):
 stamp(translate_formula p env)<=stamp(template p)+c /\
 nodes(translate_formula p env)<=nodes(template p)*width.
Proof. rewrite <-instance. split;[apply substitution;intro i;apply bill|apply nodes_replace;[exact positive|intro i;apply bill]]. Qed.
Print Assumptions substitution.
Print Assumptions annotation.
