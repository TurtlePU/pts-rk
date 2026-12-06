(** One binder in a type-telescope substitution. The newest classifier is
    shifted at zero. The original lower-interchange theorem constructs
    the lifted substitution and identifies its already written result. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram
  ArithmeticCheckerFacts ArithmeticLookupConstructors ArithmeticScopeCarrier ArithmeticShiftEnvelopes
  ArithmeticShiftTotality ArithmeticSubstitutionTransportCarrier ArithmeticSubstitutionLower
  ArithmeticSubstitutionFunctionality ArithmeticSourceModelWitnesses ArithmeticFactTransport
  ArithmeticCallSyntax ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax
  ArithmeticLookupFunctionality ArithmeticTermTowerBounds ArithmeticLocalAssignments.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariableContext.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation old b r := (model b r (Succ b)).
Local Abbreviation row b r := (fact r (Succ b)).
Local Abbreviation ext := (binary GExtend).

Section Lookup.
Variables B R V U Z S W T : term.

Record services G : Type := {
  source_model : derives G (old B R);
  scope_model : derives G (old V U);
  shift_model : derives G (old Z S);
  target_model : derives G (old W T);
  scope_room : derives G (Le (ArithmeticScopeCarrier.scope_limit B) V);
  shift_room : derives G (Le (ArithmeticShiftEnvelopes.limit V) Z);
  target_room : derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W)
}.

Variables n k u v t s h y : term.
(** t becomes s at the old cutoff. Shift zero takes u to v and t to h.
    Read which classifier the substitution on h returns at the lifted cutoff. *)
Theorem shifted_classifier G (M : services G)
 (cut : derives G (Le k n))
 (before : derives G (row B R Scope [Succ n;t]))
 (operand : derives G (row V U Scope [n;u]))
 (after : derives G (row V U Scope [n;s]))
 (sub : derives G (row B R Substitute [k;u;t;s]))
 (operand_shift : derives G (row Z S Shift [Zero;u;v]))
 (old_shift : derives G (row Z S Shift [Zero;t;h]))
 (lifted : derives G (row W T Substitute [Succ k;v;h;y])) :
 derives G (row Z S Shift [Zero;s;y]).
Proof.
 destruct M as [mr mu ms mt cv cz cw].
 pose proof (ArithmeticShiftTotality.shift_total G V U Z S n Zero s
   mu ms cz (zero G n) after) as fresh.
 eapply ex_elim; [exact fresh|].
 match goal with |- derives (?A::?C) _ =>
   pose (mv := ArithmeticSourceModelWitnesses.under_binder G A);
   pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as found
 end.
 Local Ltac carry mv premise :=
   let h := fresh in pose proof (mv _ premise) as h;
   unfold shift_formula in h;
   rewrite ?model_rename, ?fact_rename in h;
   cbn [map rename_formula rename_term] in h;
   rewrite ?ArithmeticScopeCarrier.scope_limit_rename,
           ?ArithmeticShiftEnvelopes.limit_rename,
           ?ArithmeticSubstitutionTransportCarrier.limit_rename in h;
   exact h.
 match goal with |- derives ?J _ =>
   pose proof (ArithmeticSubstitutionLower.substitute_transport J
     (shift_term B) (shift_term R) (shift_term V) (shift_term U)
     (shift_term Z) (shift_term S) (shift_term W) (shift_term T)
     (shift_term n) (shift_term k) Zero (shift_term u) (shift_term v)
     (shift_term t) (shift_term s) (Var 0) (shift_term h)
     ltac:(carry mv mr) ltac:(carry mv mu) ltac:(carry mv ms) ltac:(carry mv mt)
     ltac:(carry mv cv) ltac:(carry mv cz) ltac:(carry mv cw) (zero _ _)
     ltac:(carry mv cut) ltac:(carry mv before) ltac:(carry mv operand)
     ltac:(carry mv operand_shift) ltac:(carry mv sub) found ltac:(carry mv old_shift)) as generated;
   pose proof (ArithmeticSubstitutionFunctionality.substitution_unique J _ _ _ _ _ _ _
     ltac:(carry mv mt) generated ltac:(carry mv lifted)) as same
 end.
 unfold shift_formula; rewrite fact_rename; cbn [map rename_term].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [Zero;shift_term s;Var 0]);
   [repeat split; first [apply eq_reflexivity | exact same | exact tt] | exact found].
Qed.
End Lookup.
Print Assumptions shifted_classifier.

(** Invert the successor lookup while retaining the classifier already
    obtained in the shorter source context. *)
Lemma previous_shift G Z S D A i t h (M : derives G (old Z S))
 (inner : derives G (row Z S Lookup [D;i;t]))
 (outer : derives G (row Z S Lookup [ext D A;Succ i;h])) :
 derives G (row Z S Shift [Zero;t;h]).
Proof.
 eapply (VariableContext.tail_type _ _ _ _ _ _ _ _ M outer).
 intros J f mv old_value preceding shifted.
 pose proof (mv _ inner) as known; rewrite fact_rename in known.
 pose proof (mv _ M) as model'; rewrite model_rename in model'.
 pose proof (ArithmeticLookupFunctionality.lookup_unique J _ _ _ _ _ _
   model' preceding known) as equal.
 rewrite fact_rename; cbn [map rename_term].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [Zero;old_value;rename_term f h]);
   [repeat split; first [apply eq_reflexivity | exact equal | exact tt] | exact shifted].
Qed.

(** Price and install the destination lookup. All its variable fields
    are bounded by genuine original rows in the shift service. *)
Definition base_guard (newest : bool) Z S D A i s :=
 if newest then row Z S Code [D] else And (row Z S Code [A]) (row Z S Lookup [D;i;s]).
Definition position (newest : bool) (i : term) := if newest then Zero else Succ i.
Definition declaration (newest : bool) (A s : term) := if newest then s else A.
Local Definition register (D A i y : term) j := nth j [D;A;i;y] Zero.

Lemma lookup_price G (newest : bool) Z D A i y
 (bounds : Workspace.small G (register D A i y) Z) :
 derives G (Le (invoke Lookup [ext D A;position newest i;y]) (Workspace.price Z)).
Proof.
 pose proof (Workspace.pay G (invoke Lookup
   [ext (Var 0) (Var 1);position newest (Var 2);Var 3]) (register D A i y) Z
   ltac:(destruct newest; vm_compute; lia) bounds) as bound.
 rewrite ArithmeticCallSyntax.invoke_subst in bound; cbn [map] in bound.
 rewrite ArithmeticContextInsertionSyntax.binary_subst in bound.
 destruct newest; exact bound.
Qed.

Lemma store_lookup G (newest : bool) Z S W T D A i s y
 (small : derives G (old Z S)) (large : derives G (old W T))
 (room : derives G (Le (Workspace.price Z) W))
 (guard : derives G (base_guard newest Z S D A i s))
 (shifted : derives G (row Z S Shift [Zero;s;y])) :
 derives G (row W T Lookup [ext D (declaration newest A s);position newest i;y]).
Proof.
 pose (inc := transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G Z) room).
 pose (send := fun op xs => ArithmeticModelCarrier.original_fact G Z W S T op xs inc small large).
 pose (sy := Workspace.field _ _ _ _ _ 2 shifted).
 pose (ss := Workspace.field _ _ _ _ _ 1 shifted).
 destruct newest; cbn [base_guard position declaration] in *.
 - pose (sd := Workspace.field _ _ _ _ _ 0 guard).
   apply ArithmeticLookupConstructors.zero; [exact large | exact (send _ _ guard) |
     exact (send _ _ shifted) |].
   eapply transitive; [apply (lookup_price G true Z D s Zero y) | exact room].
   intros [|[|[|[|j]]]]; cbn [register nth]; first [assumption | apply zero | destruct j; apply zero].
 - pose (coded := and_left _ _ _ guard). pose (previous := and_right _ _ _ guard).
   pose (sd := Workspace.field _ _ _ _ _ 0 previous).
   pose (sa := Workspace.field _ _ _ _ _ 0 coded).
   pose (si := Workspace.field _ _ _ _ _ 1 previous).
   apply (ArithmeticLookupConstructors.successor G W T D A i s y large
     (send _ _ coded) (send _ _ previous) (send _ _ shifted)).
   eapply transitive; [apply (lookup_price G false Z D A i y) | exact room].
   intros [|[|[|[|j]]]]; cbn [register nth]; first [assumption | apply zero | destruct j; apply zero].
Qed.

Section Lift.
Variables B R V U Z S W T : term.
Variables G : list formula.
Variable M : services B R V U Z S W T G.
Variables n k u v t s h y : term.
Hypothesis cut : derives G (Le k n).
Hypothesis before : derives G (row B R Scope [Succ n;t]).
Hypothesis operand : derives G (row V U Scope [n;u]).
Hypothesis after : derives G (row V U Scope [n;s]).
Hypothesis sub : derives G (row B R Substitute [k;u;t;s]).
Hypothesis operand_shift : derives G (row Z S Shift [Zero;u;v]).
Hypothesis lifted : derives G (row W T Substitute [Succ k;v;h;y]).
Hypothesis room : derives G (Le (Workspace.price Z) W).

Lemma install (newest : bool) D A i
 (guard : derives G (base_guard newest Z S D A i s))
 (old_shift : derives G (row Z S Shift [Zero;t;h])) :
 derives G (row W T Lookup [ext D (declaration newest A s);position newest i;y]).
Proof.
 eapply store_lookup; [exact (shift_model _ _ _ _ _ _ _ _ _ M) |
   exact (target_model _ _ _ _ _ _ _ _ _ M) | exact room | exact guard |].
 exact (shifted_classifier B R V U Z S W T n k u v t s h y G M
   cut before operand after sub operand_shift old_shift lifted).
Qed.

Theorem newest C D (coded : derives G (row Z S Code [D]))
 (source : derives G (row Z S Lookup [ext C t;Zero;h])) :
 derives G (row W T Lookup [ext D s;Zero;y]).
Proof.
 apply (install true D Zero Zero coded).
 eapply VariableContext.head_type; [exact (shift_model _ _ _ _ _ _ _ _ _ M) | exact source].
Qed.

Theorem older C D A A' i j (coded : derives G (row Z S Code [A']))
 (src_inner : derives G (row Z S Lookup [C;i;t]))
 (src_outer : derives G (row Z S Lookup [ext C A;Succ i;h]))
 (dst_inner : derives G (row Z S Lookup [D;j;s])) :
 derives G (row W T Lookup [ext D A';Succ j;y]).
Proof.
 apply (install false D A' j (and_intro _ _ _ coded dst_inner)).
 eapply previous_shift; [exact (shift_model _ _ _ _ _ _ _ _ _ M) | exact src_inner | exact src_outer].
Qed.
End Lift.

Print Assumptions newest.
Print Assumptions older.
