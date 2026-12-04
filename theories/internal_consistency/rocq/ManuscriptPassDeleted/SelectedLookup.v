(** A fixed-carrier invariant for the removed declaration. Quantification
    ranges over all classifier codes actually returned by original Lookup. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments
  ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticBinaryConstructors
  ArithmeticDomainSyntax ArithmeticQuantifierBlocks.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptPassDeleted Require DeletedIndex.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation up := ArithmeticClauseFormula.up.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation ext := TypingProgram.extend.
Local Abbreviation moves := ArithmeticSourceModelWitnesses.extends.

Definition point B R W T k D A h :=
  Imp (row B R Lookup [D;k;h]) (row W T Shift [k;A;h]).
Definition invariant B R W T k D A := ArithmeticBoundedQuantifierBlocks.alls 1 B
  (point (up 1 B) (up 1 R) (up 1 W) (up 1 T) (up 1 k) (up 1 D) (up 1 A) (Var 0)).
Lemma point_sub B R W T k D A h f : subst_formula f (point B R W T k D A h) =
  point (st f B) (st f R) (st f W) (st f T) (st f k) (st f D) (st f A) (st f h).
Proof. unfold point; cbn [subst_formula]; rewrite !fact_subst; reflexivity. Qed.
Lemma point_ren B R W T k D A h f : rename_formula f (point B R W T k D A h) =
  point (rn f B) (rn f R) (rn f W) (rn f T) (rn f k) (rn f D) (rn f A) (rn f h).
Proof. unfold point; cbn [rename_formula]; rewrite !fact_rename; reflexivity. Qed.
Lemma invariant_ren B R W T k D A f : rename_formula f (invariant B R W T k D A) =
  invariant (rn f B) (rn f R) (rn f W) (rn f T) (rn f k) (rn f D) (rn f A).
Proof. unfold invariant; rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,
  !ArithmeticBoundedClauseSyntax.up_rename; reflexivity. Qed.
Lemma small B R W T k D A : bounded (invariant B R W T k D A).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp; apply fact_bounded. Qed.

Theorem use G B R W T k D A h (P : derives G (invariant B R W T k D A))
  (L : derives G (row B R Lookup [D;k;h])) : derives G (row W T Shift [k;A;h]).
Proof.
  pose proof (ArithmeticUniversalBlocks.assigned 1 G B _ (fun _=>h)
    ltac:(intros;exact (Workspace.field _ _ _ _ _ 2 L)) P) as at_h.
  rewrite point_sub,!ArithmeticLocalAssignments.assign_up in at_h.
  exact (imp_elim _ _ _ at_h L).
Qed.

Local Lemma introduce G B R W T k D A
  (go : forall J f h, moves G J f ->
    derives J (row (rn f B) (rn f R) Lookup [rn f D;rn f k;h]) ->
    derives J (row (rn f W) (rn f T) Shift [rn f k;rn f A;h])) :
  derives G (invariant B R W T k D A).
Proof.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  apply (go _ (fun i=>1+i) (Var 0)); [intros F p; apply under,ArithmeticBoundedQuantifierBlocks.push,p | apply here].
Qed.

From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
Theorem initial G B R W T D A (source : derives G (raw B R))
  (target : derives G (raw W T)) (inc : derives G (Le B W)) :
  derives G (invariant B R W T Zero (ext D A) A).
Proof.
  apply introduce; intros J f h mv l.
  unfold TypingProgram.extend in l; rewrite ArithmeticBinaryConstructors.binary_rename in l.
  pose proof (mv _ source) as s; pose proof (mv _ target) as t; rewrite model_rename in s,t.
  exact (ArithmeticModelCarrier.original_fact J _ _ _ _ Shift _ (mv _ inc) s t
    (DeletedIndex.newest J _ _ _ _ _ s l)).
Qed.

Theorem extend G B R W T k D C A A' (source : derives G (raw B R))
  (target : derives G (raw W T)) (room : derives G (Le (Workspace.price B) W))
  (shifted : derives G (row B R Shift [Zero;A;A']))
  (prior : derives G (invariant B R W T k D A)) :
  derives G (invariant B R W T (Succ k) (ext D C) A').
Proof.
  apply introduce; intros I f h mv outer.
  unfold TypingProgram.extend in outer; rewrite ArithmeticBinaryConstructors.binary_rename in outer.
  pose proof (mv _ source) as s; rewrite model_rename in s.
  eapply (VariableContext.tail_type I (rn f B) (rn f R) (rn f D) (rn f C) (rn f k) h _ s outer).
  intros J z next inner l rising.
  pose proof (next _ s) as small_model; rewrite model_rename in small_model.
  pose proof (next _ (mv _ target)) as large_model; rewrite !model_rename in large_model.
  pose proof (next _ (mv _ room)) as space; cbn [rename_formula] in space.
  unfold Workspace.price in space; rewrite !ArithmeticTermTowerBounds.iterate_rename in space.
  pose proof (next _ (mv _ prior)) as inv; rewrite !invariant_ren in inv.
  pose proof (next _ (mv _ shifted)) as arg; rewrite !fact_rename in arg.
  pose proof (next _ outer) as outer'; rewrite fact_rename in outer'; cbn [map rename_term] in outer'.
  rewrite ArithmeticBinaryConstructors.binary_rename in outer'.
  rewrite fact_rename; cbn [map rename_term].
  eapply DeletedIndex.lift; [exact small_model|exact large_model|exact space|exact l|exact outer'|exact arg|].
  exact (use _ _ _ _ _ _ _ _ _ inv l).
Qed.

Definition sentence := let B:=Var 8 in let R:=Var 7 in let W:=Var 6 in let T:=Var 5 in
  let k:=Var 4 in let D:=Var 3 in let C:=Var 2 in let A:=Var 1 in let A':=Var 0 in
  ArithmeticQuantifierBlocks.alls 9 (Imp (raw B R) (Imp (raw W T)
    (Imp (Le (Workspace.price B) W) (Imp (row B R Shift [Zero;A;A'])
    (Imp (invariant B R W T k D A) (invariant B R W T (Succ k) (ext D C) A')))))).
Theorem uniform : derives [] sentence.
Proof.
  do 9 apply all_intro; do 5 apply imp_intro.
  apply (extend _ (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
  - do 4 apply under; apply here.
  - do 3 apply under; apply here.
  - do 2 apply under; apply here.
  - apply under,here.
  - apply here.
Qed.
Print Assumptions uniform.
