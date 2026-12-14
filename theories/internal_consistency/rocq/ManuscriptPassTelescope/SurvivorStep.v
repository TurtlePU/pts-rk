(** The predecessor destination lookup can already be in the final model.
    Complete the new lookup at its own address, whose fields come from
    the small source, the declaration guard and the shifted classifier. *)
From ManuscriptPassTelescope Require Export Survivors.
From ManuscriptPassLookup Require BinderLookup.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticIndexBump ArithmeticIndexBumpValues
  ArithmeticLookupConstructors ArithmeticScopeCarrier ArithmeticLookupScope ArithmeticShiftEnvelopes
  ArithmeticExistingRawSubstitution ArithmeticSubstitutionScope ArithmeticSubstitutionTransportCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term. Local Abbreviation ext := (binary GExtend).
Local Abbreviation bump := ArithmeticIndexBump.bump.
Local Ltac member := simpl;tauto.
Local Ltac raw m i := exact (model_at m i ltac:(member)).

Record site G e n k C D u v A A' := {
  cut : derives G (Le k n);
  context : derives G (rows e 0 Context [Succ n;C]);
  operand : derives G (rows e 2 Scope [n;u]);
  operand_shift : derives G (rows e 8 Shift [Zero;u;v]);
  before : derives G (rows e 4 Scope [Succ n;A]);
  declaration : derives G (rows e 4 Substitute [k;u;A;A']);
  coded_context : derives G (rows e 8 Code [D]);
  coded_declaration : derives G (rows e 8 Code [A'])
}.
Arguments cut {_ _ _ _ _ _ _ _ _ _}. Arguments context {_ _ _ _ _ _ _ _ _ _}.
Arguments operand {_ _ _ _ _ _ _ _ _ _}. Arguments operand_shift {_ _ _ _ _ _ _ _ _ _}.
Arguments before {_ _ _ _ _ _ _ _ _ _}. Arguments declaration {_ _ _ _ _ _ _ _ _ _}.
Arguments coded_context {_ _ _ _ _ _ _ _ _ _}. Arguments coded_declaration {_ _ _ _ _ _ _ _ _ _}.
Local Ltac send mv p := let h:=fresh in pose proof (mv _ p) as h;
  unfold rows in h; rewrite fact_rename in h; exact h.
Lemma move_site G J f e n k C D u v A A' (mv : ArithmeticSourceModelWitnesses.extends G J f)
  (p : site G e n k C D u v A A') :
  site J (act f e) (rn f n) (rn f k) (rn f C) (rn f D) (rn f u) (rn f v) (rn f A) (rn f A').
Proof. constructor; first [exact (mv _ (cut p))|send mv (context p)|send mv (operand p)|
  send mv (operand_shift p)|send mv (before p)|send mv (declaration p)|
  send mv (coded_context p)|send mv (coded_declaration p)]. Qed.
Definition services G e (M : banks G e) :
  BinderLookup.services (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 10) (e 11) G.
Proof. constructor; [raw M 4|raw M 6|raw M 8|raw M 10|exact (scope_output M)|exact (shifting M)|exact (square M)]. Defined.

Lemma lift_value G e n k u v t s h y (M : banks G e)
  (K : derives G (Le k n)) (sc : derives G (rows e 4 Scope [Succ n;t]))
  (arg : derives G (rows e 2 Scope [n;u])) (vs : derives G (rows e 8 Shift [Zero;u;v]))
  (sub : derives G (rows e 4 Substitute [k;u;t;s])) (ts : derives G (rows e 8 Shift [Zero;t;h]))
  (out : derives G (rows e 10 Substitute [Succ k;v;h;y])) :
  derives G (rows e 8 Shift [Zero;s;y]).
Proof.
  pose (au := copy G e M 2 6 ltac:(member) ltac:(member)
    (transitive _ _ _ _ (include_scope M) (bv _ _ M)) Scope _ arg).
  pose (ss := ArithmeticSubstitutionScope.scope_substitute G (e 4) (e 6) (e 5) (e 7) n k u t s
    (scope_output M) (model_at M 4 ltac:(member)) (model_at M 6 ltac:(member)) K sc au sub).
  exact (BinderLookup.shifted_classifier _ _ _ _ _ _ _ _ n k u v t s h y G
    (services _ _ M) K sc au ss sub vs ts out).
Qed.

Lemma head G e n k C D u v A A' h y (M : banks G e) (p : site G e n k C D u v A A')
  (src : derives G (rows e 0 Lookup [ext C A;Zero;h]))
  (sub : derives G (rows e 10 Substitute [Succ k;v;h;y])) :
  derives G (rows e 10 Lookup [ext D A';Zero;y]).
Proof.
  pose (source := copy G e M 0 8 ltac:(member) ltac:(member) (sz _ _ M) Lookup _ src).
  pose (sh := ManuscriptPassPreservation.VariableContext.head_type _ _ _ _ _ _ (model_at M 8 ltac:(member)) source).
  pose (result := lift_value _ _ _ _ _ _ _ _ _ _ M (cut p) (before p) (operand p) (operand_shift p) (declaration p) sh sub).
  exact (BinderLookup.store_lookup G true _ _ _ _ D Zero Zero A' y (model_at M 8 ltac:(member))
    (model_at M 10 ltac:(member)) (writing M) (coded_context p) result).
Qed.

Theorem inner G e n k C D u v A A' i j t s h y (M : banks G e) (p : site G e n k C D u v A A')
  (prior : derives G (mapped e k C D u)) (index : derives G (bump k j i))
  (lookup : derives G (rows e 0 Lookup [C;i;t])) (shift : derives G (rows e 0 Shift [Zero;t;h]))
  (scope : derives G (rows e 2 Scope [Succ n;t])) (sub : derives G (rows e 4 Substitute [k;u;t;s]))
  (out : derives G (rows e 10 Substitute [Succ k;v;h;y])) :
  derives G (rows e 10 Lookup [ext D A';Succ j;y]).
Proof.
  pose (bw := transitive _ _ _ _ (bz _ _ M) (zw _ _ M)).
  pose (known := use G e k C D u i j t s M prior index lookup (copy _ _ M 4 10 ltac:(member) ltac:(member) bw _ _ sub)).
  pose (small_scope := copy _ _ M 2 4 ltac:(member) ltac:(member) (include_scope M) _ _ scope).
  pose (old_shift := copy _ _ M 0 8 ltac:(member) ltac:(member) (sz _ _ M) _ _ shift).
  pose (shifted := lift_value _ _ _ _ _ _ _ _ _ _ M (cut p) small_scope (operand p) (operand_shift p) sub old_shift out).
  pose (to_final := copy G e M 8 10 ltac:(member) ltac:(member) (zw _ _ M)).
  apply (ArithmeticLookupConstructors.successor G _ _ D A' j s y (model_at M 10 ltac:(member))
    (to_final _ _ (coded_declaration p)) known (to_final _ _ shifted)).
  eapply transitive; [apply (BinderLookup.lookup_price G false (e 8) D A' j y)|exact (writing M)].
  change (Workspace.small G (fun l=>nth l [D;A';j;y] Zero) (e 8)).
  pose (small_j := transitive _ _ _ _ (ArithmeticIndexBumpValues.growth _ _ _ _ index)
    (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 lookup) (sz _ _ M))).
  intros [|[|[|[|l]]]]; cbn [nth]; first [exact (Workspace.field _ _ _ _ _ 0 (coded_context p))|
    exact (Workspace.field _ _ _ _ _ 0 (coded_declaration p))|exact small_j|
    exact (Workspace.field _ _ _ _ _ 2 shifted)|destruct l; apply zero].
Qed.

Theorem older G e n k C D u v A A' i j h y (M : banks G e) (p : site G e n k C D u v A A')
  (prior : derives G (mapped e k C D u)) (index : derives G (bump k j i))
  (lookup : derives G (rows e 0 Lookup [ext C A;Succ i;h]))
  (out : derives G (rows e 10 Substitute [Succ k;v;h;y])) :
  derives G (rows e 10 Lookup [ext D A';Succ j;y]).
Proof.
  eapply (ManuscriptPassPreservation.VariableContext.tail_type G _ _ C A i h _ (model_at M 0 ltac:(member)) lookup).
  intros I f mv t orig sh.
  pose (b := move _ _ _ _ mv M). pose (site1 := move_site _ _ _ _ _ _ _ _ _ _ _ _ mv p).
  pose (sc := ArithmeticLookupScope.scope_lookup I _ _ _ _ (Succ (rn f n)) (rn f C) (rn f i) t
    (scope_input b) (model_at b 0 ltac:(member)) (model_at b 2 ltac:(member)) (context site1) orig).
  pose (val := ArithmeticExistingRawSubstitution.construct I _ _ _ _ (rn f n) (rn f k) (rn f u) t
    (model_at b 2 ltac:(member)) (model_at b 4 ltac:(member)) (generate b) (operand site1) sc (cut site1)).
  pose proof (mv _ prior) as inv; rewrite mapped_ren in inv.
  pose proof (mv _ out) as dest; unfold rows in dest; rewrite fact_rename in dest.
  unfold rows; rewrite fact_rename; cbn [map rename_term]; rewrite ArithmeticBinaryConstructors.binary_rename.
  eapply ex_elim; [exact val|].
  match goal with |-derives (?F::?K) _=>pose (z:=ArithmeticSourceModelWitnesses.under_binder I F);
    pose (found:=and_right _ _ _ (here K F)) end.
  pose (b2 := move _ _ _ _ z b). pose (site2 := move_site _ _ _ _ _ _ _ _ _ _ _ _ z site1).
  pose proof (z _ inv) as inv2; unfold shift_formula in inv2; rewrite mapped_ren in inv2.
  unfold shift_formula; rewrite fact_rename; cbn [map rename_term]; rewrite ArithmeticBinaryConstructors.binary_rename.
  apply (inner _ _ _ _ _ _ _ _ _ _ (shift_term (rn f i)) (shift_term (rn f j)) (shift_term t) (Var 0)
    (shift_term (rn f h)) (shift_term (rn f y)) b2 site2 inv2).
  - exact (z _ (mv _ index)).
  - pose proof (z _ orig) as r; unfold shift_formula in r; rewrite fact_rename in r; exact r.
  - pose proof (z _ sh) as r; unfold shift_formula in r; rewrite fact_rename in r; exact r.
  - pose proof (z _ sc) as r; unfold shift_formula in r; rewrite fact_rename in r; exact r.
  - exact found.
  - pose proof (z _ dest) as r; unfold shift_formula in r; rewrite fact_rename in r; exact r.
Qed.
Print Assumptions older.
