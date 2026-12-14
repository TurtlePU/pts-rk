(** Close the surviving-variable lookup invariant at both index boundaries.
    The induction hypothesis and conclusion have identical six raw models. *)
From ManuscriptPassTelescope Require Export SurvivorStep.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticIndexBump ArithmeticIndexBumpValues
  ArithmeticSuccessorDeductions ArithmeticSortedLookupExtension ArithmeticBinaryConstructors ArithmeticQuantifierBlocks.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term. Local Abbreviation ext := (binary GExtend).
Local Abbreviation bump := ArithmeticIndexBump.bump.

Local Lemma push_banks G X e (b : banks G e) : banks (X::G) e.
Proof. constructor; [intros i h;apply under;exact (model_at b i h)|..];
  apply under; first [exact (scope_input b)|exact (generate b)|exact (include_scope b)|
    exact (scope_output b)|exact (shifting b)|exact (square b)|exact (writing b)]. Qed.
Local Lemma push_site G X e n k C D u v A A' (p : site G e n k C D u v A A') :
  site (X::G) e n k C D u v A A'.
Proof. constructor; apply under; first [exact (cut p)|exact (context p)|exact (operand p)|
  exact (operand_shift p)|exact (before p)|exact (declaration p)|exact (coded_context p)|exact (coded_declaration p)]. Qed.

Lemma successor G e n k C D u v A A' i j h y (m : banks G e) (p : site G e n k C D u v A A')
  (prior : derives G (mapped e k C D u)) (index : derives G (bump (Succ k) (Succ j) i))
  (old : derives G (rows e 0 Lookup [ext C A;i;h])) (out : derives G (rows e 10 Substitute [Succ k;v;h;y])) :
  derives G (rows e 10 Lookup [ext D A';Succ j;y]).
Proof.
  eapply or_elim; [exact (ArithmeticDiscreteOrder.compare G k j)| |].
  - assert (lower : derives (Le k j::G) (bump k j (Succ j)))
      by (apply or_right,and_intro; [apply here|apply eq_reflexivity]).
    pose (same := ArithmeticIndexBumpValues.successor_square _ _ _ _ _ lower (under _ _ _ index)).
    exact (older _ _ _ _ _ _ _ _ _ _ (Succ j) j h y (push_banks _ _ _ m)
      (push_site _ _ _ _ _ _ _ _ _ _ _ p) (under _ _ _ prior) lower
      (lookup_index _ _ _ _ _ _ _ same (under _ _ _ old)) (under _ _ _ out)).
  - assert (lower : derives (Le (Succ j) k::G) (bump k j j))
      by (apply or_left,and_intro; [apply here|apply eq_reflexivity]).
    pose (same := ArithmeticIndexBumpValues.successor_square _ _ _ _ _ lower (under _ _ _ index)).
    exact (older _ _ _ _ _ _ _ _ _ _ j j h y (push_banks _ _ _ m)
      (push_site _ _ _ _ _ _ _ _ _ _ _ p) (under _ _ _ prior) lower
      (lookup_index _ _ _ _ _ _ _ same (under _ _ _ old)) (under _ _ _ out)).
Qed.

Lemma at_point G e n k C D u v A A' i j h y (m : banks G e) (p : site G e n k C D u v A A')
  (prior : derives G (mapped e k C D u)) (index : derives G (bump (Succ k) j i))
  (old : derives G (rows e 0 Lookup [ext C A;i;h])) (out : derives G (rows e 10 Substitute [Succ k;v;h;y])) :
  derives G (rows e 10 Lookup [ext D A';j;y]).
Proof.
  eapply (ArithmeticSortedLookupExtension.split_index G j); [intros J f mv eqj|intros J f j' mv eqj].
  all: pose (b := move _ _ _ _ mv m); pose (frame := move_site _ _ _ _ _ _ _ _ _ _ _ _ mv p);
    pose proof (mv _ old) as source; unfold rows in source; rewrite fact_rename in source;
    cbn [map rename_term] in source; rewrite ArithmeticBinaryConstructors.binary_rename in source;
    pose proof (mv _ out) as dest; unfold rows in dest; rewrite fact_rename in dest;
    pose (bump' := ArithmeticIndexBump.input_equal J _ _ _ _ eqj (mv _ index));
    unfold rows; rewrite fact_rename; cbn [map rename_term]; rewrite ArithmeticBinaryConstructors.binary_rename;
    eapply lookup_index; [exact (symmetry _ _ _ eqj)|].
  - pose (at_zero := ArithmeticIndexBump.below_value J (Succ (rn f k)) Zero (rn f i)
      (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _)) bump').
    exact (head _ _ _ _ _ _ _ _ _ _ _ _ b frame (lookup_index _ _ _ _ _ _ _ at_zero source) dest).
  - pose proof (mv _ prior) as ih; rewrite mapped_ren in ih.
    exact (successor _ _ _ _ _ _ _ _ _ _ _ _ _ _ b frame ih bump' source dest).
Qed.

Theorem extend G e n k C D u v A A' (m : banks G e) (p : site G e n k C D u v A A')
  (prior : derives G (mapped e k C D u)) : derives G (mapped e (Succ k) (ext C A) (ext D A') v).
Proof.
  apply introduce; intros J f mv i j h y index old out.
  rewrite ArithmeticBinaryConstructors.binary_rename in old |- *.
  pose proof (mv _ prior) as ih; rewrite mapped_ren in ih.
  exact (at_point _ _ _ _ _ _ _ _ _ _ i j h y (move _ _ _ _ mv m)
    (move_site _ _ _ _ _ _ _ _ _ _ _ _ mv p) ih index old out).
Qed.

Definition service (e : env) := And (old e 0) (And (old e 2) (And (old e 4) (And (old e 6)
  (And (old e 8) (And (old e 10) (And (Le (ArithmeticScopeCarrier.scope_limit (e 0)) (e 2))
  (And (Le (ArithmeticRawSubstitutionModelSyntax.target (e 2)) (e 4)) (And (Le (e 2) (e 4))
  (And (Le (ArithmeticScopeCarrier.scope_limit (e 4)) (e 6)) (And (Le (ArithmeticShiftEnvelopes.limit (e 6)) (e 8))
  (And (Le (ArithmeticSubstitutionTransportCarrier.limit (e 8)) (e 10)) (Le (Workspace.price (e 8)) (e 10))))))))))))).
Definition fields e n k C D u v A A' := And (Le k n) (And (rows e 0 Context [Succ n;C]) (And (rows e 2 Scope [n;u])
  (And (rows e 8 Shift [Zero;u;v]) (And (rows e 4 Scope [Succ n;A]) (And (rows e 4 Substitute [k;u;A;A'])
  (And (rows e 8 Code [D]) (rows e 8 Code [A']))))))).
Local Ltac tail_at n H :=
  lazymatch n with 0 => constr:(H)
  | S ?r => let next := constr:(and_right _ _ _ H) in tail_at r next end.
Local Ltac take n H := let h := tail_at n H in exact (and_left _ _ _ h).
Local Ltac last_at n H := let h := tail_at n H in exact h.
Definition bank_inputs G e (d:derives G (service e)) : banks G e.
Proof. constructor.
  - intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] member.
    all: try solve [exfalso; cbn in member; lia].
    + take 0 d.
    + take 1 d.
    + take 2 d.
    + take 3 d.
    + take 4 d.
    + take 5 d.
  - take 6 d.
  - take 7 d.
  - take 8 d.
  - take 9 d.
  - take 10 d.
  - take 11 d.
  - last_at 12 d.
Defined.
Definition field_inputs G e n k C D u v A A' (d:derives G (fields e n k C D u v A A')) :
  site G e n k C D u v A A'.
Proof. constructor; [take 0 d|take 1 d|take 2 d|take 3 d|take 4 d|take 5 d|take 6 d|last_at 7 d]. Defined.
Definition sentence := let n:=Var 12 in let k:=Var 13 in let C:=Var 14 in let D:=Var 15 in
  let u:=Var 16 in let v:=Var 17 in let A:=Var 18 in let A':=Var 19 in
  ArithmeticQuantifierBlocks.alls 20 (Imp (service Var) (Imp (fields Var n k C D u v A A')
    (Imp (mapped Var k C D u) (mapped Var (Succ k) (ext C A) (ext D A') v)))).
Theorem uniform : derives [] sentence.
Proof.
  do 20 apply all_intro; do 3 apply imp_intro.
  exact (extend _ Var (Var 12) (Var 13) (Var 14) (Var 15) (Var 16) (Var 17) (Var 18) (Var 19)
    (bank_inputs _ _ (under _ _ _ (under _ _ _ (here _ _))))
    (field_inputs _ _ _ _ _ _ _ _ _ _ (under _ _ _ (here _ _))) (here _ _)).
Qed.
Print Assumptions uniform.
