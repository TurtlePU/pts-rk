(** Compare variable observations with the original direct environment
    reader at every index, including below arbitrary dependent binders. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticFactTransport ArithmeticCallCongruence
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticRelativeHornArguments ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornActions
 ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentInsertionLookup ArithmeticEnvironmentInsertionProgram
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticStrongInduction
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticHornProofs
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCallSyntax ArithmeticBinaryConstructors.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases ArgumentSelection LookupSpine.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation sh := shift_term.
Local Abbreviation cell := (binary GExtend).
Local Abbreviation get T W E i ds := (fact T (Succ W) Positive [E;i;ds]).
Local Abbreviation look H V E i q := (fact H (Succ V) Lookup [E;i;q]).
Local Abbreviation allowed H V ds q := (fact H (Succ V) Maximum [ds;q]).

Definition agrees V H E i ds q := Imp (Le (invoke Lookup [E;i;q]) V)
  (Iff (look H V E i q) (allowed H V ds q)).
Definition hypothesis W T V H ds q i := BAll W
  (Imp (get (sh T) (sh W) (Var 0) (sh i) (sh ds))
       (agrees (sh V) (sh H) (Var 0) (sh i) (sh ds) (sh q))).
Definition property W T V H ds q := hypothesis (sh W) (sh T) (sh V) (sh H) (sh ds) (sh q) (Var 0).

Lemma agrees_rename V H E i ds q f : rename_formula f (agrees V H E i ds q) =
 agrees (rename_term f V) (rename_term f H) (rename_term f E) (rename_term f i)
   (rename_term f ds) (rename_term f q).
Proof.
  unfold agrees,Iff; cbn [rename_formula]; rewrite !fact_rename,ArithmeticCallSyntax.invoke_rename; reflexivity.
Qed.
Lemma agrees_subst V H E i ds q f : subst_formula f (agrees V H E i ds q) =
 agrees (subst_term f V) (subst_term f H) (subst_term f E) (subst_term f i)
   (subst_term f ds) (subst_term f q).
Proof.
  unfold agrees,Iff; cbn [subst_formula]; rewrite !fact_subst,ArithmeticCallSyntax.invoke_subst; reflexivity.
Qed.
Lemma hyp_rename W T V H ds q i f : rename_formula f (hypothesis W T V H ds q i) =
 hypothesis (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H)
   (rename_term f ds) (rename_term f q) (rename_term f i).
Proof.
  unfold hypothesis,BAll; cbn [rename_formula]; rewrite fact_rename,agrees_rename;
    cbn [map rename_term]; now rewrite !ArithmeticFormulaActions.rename_shift.
Qed.
Lemma hyp_subst W T V H ds q i f : subst_formula f (hypothesis W T V H ds q i) =
 hypothesis (subst_term f W) (subst_term f T) (subst_term f V) (subst_term f H)
   (subst_term f ds) (subst_term f q) (subst_term f i).
Proof.
  unfold hypothesis,BAll; cbn [subst_formula]; rewrite fact_subst,agrees_subst;
    cbn [map subst_term]; now rewrite !ArithmeticDigitSubstitution.lift_shift.
Qed.
Lemma prop_rename W T V H ds q f : rename_formula (lift_rename f) (property W T V H ds q) =
 property (rename_term f W) (rename_term f T) (rename_term f V) (rename_term f H)
   (rename_term f ds) (rename_term f q).
Proof. unfold property; rewrite hyp_rename,!ArithmeticFormulaActions.rename_shift; reflexivity. Qed.
Lemma prop_inst W T V H ds q i : inst i (property W T V H ds q) = hypothesis W T V H ds q i.
Proof. unfold inst,property; rewrite hyp_subst,!instantiate_shift_term; reflexivity. Qed.

Definition use_hyp G W T V H E i ds q (IH : derives G (hypothesis W T V H ds q i))
 (D : derives G (get T W E i ds)) : derives G (agrees V H E i ds q).
Proof.
  pose proof (all_elim _ _ E IH) as A; unfold inst in A; cbn [subst_formula] in A.
  rewrite fact_subst,agrees_subst in A; cbn [map subst_term replace_zero] in A; rewrite !instantiate_shift_term in A.
  eapply imp_elim; [eapply imp_elim; [exact A|apply reflects; exact (field_bound _ _ _ _ [E;i;ds] 0 D)]|exact D].
Defined.

Definition agree_new G V R m H E ds q (M : derives G (ObservationProgram.model V R m H)) :
 derives G (agrees V H (cell E ds) Zero ds q).
Proof.
  apply imp_intro,and_intro; apply imp_intro.
  - eapply newest; [do 2 apply under; exact M|apply here].
  - eapply push_newest; [do 2 apply under; exact M|apply here|apply under,here].
Defined.

Definition agree_old G V R m H E xs ds i q (M : derives G (ObservationProgram.model V R m H))
 (B : derives G (agrees V H E i ds q)) : derives G (agrees V H (cell E xs) (Succ i) ds q).
Proof.
  apply imp_intro.
  match goal with |- derives ?C _ =>
    assert (TC : derives C (Le (invoke Lookup [E;i;q]) V))
      by (eapply transitive; [apply tail_bound|apply here]);
    assert (K : derives C (Iff (look H V E i q) (allowed H V ds q)))
      by (eapply imp_elim; [apply under;exact B|exact TC]) end.
  apply and_intro; apply imp_intro.
  - eapply forward; [apply under;exact K|eapply pop_old; [do 2 apply under;exact M|apply here]].
  - eapply push_old; [do 2 apply under;exact M|eapply backward; [apply under;exact K|apply here]|apply under,here].
Defined.

Definition cast_agreement G V H E i ds F j xs q (EE : derives G (Eq E F))
 (II : derives G (Eq i j)) (SS : derives G (Eq ds xs)) (D : derives G (agrees V H E i ds q)) :
 derives G (agrees V H F j xs q).
Proof.
  assert (A : ArithmeticFactTransport.fields G [E;i;q] [F;j;q])
    by (repeat split; auto using eq_reflexivity).
  pose proof (ArithmeticFactTransport.call_equal G Lookup _ _ A) as EQ.
  apply imp_intro.
  match goal with |- derives ?J _ =>
    assert (L : derives J (Iff (look H V E i q) (allowed H V ds q)))
      by (eapply imp_elim; [apply under;exact D|eapply left_equality; [apply under,symmetry;exact EQ|apply here]]) end.
  apply and_intro; apply imp_intro.
  - eapply ArithmeticFactTransport.transport with (xs:=[ds;q]);
      [repeat split; first [apply eq_reflexivity|do 2 apply under; exact SS|exact tt]|].
    eapply forward; [apply under; exact L|].
    eapply ArithmeticFactTransport.transport with (xs:=[F;j;q]);
      [repeat split; first [apply eq_reflexivity|do 2 apply under;apply symmetry;assumption|exact tt]|apply here].
  - eapply ArithmeticFactTransport.transport with (xs:=[E;i;q]);
      [repeat split; first [apply eq_reflexivity|do 2 apply under;assumption|exact tt]|].
    eapply backward; [apply under;exact L|].
    eapply ArithmeticFactTransport.transport with (xs:=[xs;q]);
      [repeat split; first [apply eq_reflexivity|do 2 apply under;apply symmetry;exact SS|exact tt]|apply here].
Defined.

Local Ltac source_field xs k :=
  lazymatch goal with
  | |- derives (matrix ?r ?R ?m ?H ?n (ArithmeticHereditaryProgram.query _ ?actual) :: ?C) _ =>
    let F := fresh "field" in
    pose proof (argument _ r R m H n Positive xs actual k eq_refl
      (here C (matrix r R m H n (invoke Positive actual)))) as F;
    cbn [nth] in F; exact F end.

Definition one_step G W T R m V H ds q E i
 (Read : derives G (ArithmeticHereditaryFacts.model W R m T (Succ W)))
 (Obs : derives G (ObservationProgram.model V R m H))
 (Past : derives G (before (property W T V H ds q) i))
 (D : derives G (get T W E i ds)) : derives G (agrees V H E i ds q).
Proof.
  eapply (ArithmeticHereditaryFacts.cases _ ArithmeticHereditaryProgram.EnvGet);
    [|exact Read|exact D].
  change (branches [ArithmeticHereditaryProgram.get_zero;ArithmeticHereditaryProgram.get_successor]
    G W R m T (Succ W) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [E;i;ds])
    (agrees V H E i ds q)).
  split; [|split; [|exact tt]]; unfold branch,raise; rewrite agrees_rename.
  - pose proof (ArithmeticBoundedQuantifierBlocks.push 2 W G _ Obs) as O.
    unfold raise in O; rewrite ArgumentSelection.model_rename in O.
    eapply cast_agreement with (E:=cell (Var 0) (Var 1)) (i:=Zero) (ds:=Var 1).
    all: try (first [source_field [cell (Var 0) (Var 1);Zero;Var 1] 0|
      source_field [cell (Var 0) (Var 1);Zero;Var 1] 1|source_field [cell (Var 0) (Var 1);Zero;Var 1] 2]).
    apply agree_new with (R:=rename_term (fun z=>2+z) R) (m:=rename_term (fun z=>2+z) m), under,O.
  - pose proof (ArithmeticBoundedQuantifierBlocks.push 4 W G _ Obs) as O.
    pose proof (ArithmeticBoundedQuantifierBlocks.push 4 W G _ Past) as P.
    unfold raise in O,P; rewrite ArgumentSelection.model_rename in O; rewrite before_rename,prop_rename in P.
    set (f := fun z=>4+z).
    lazymatch goal with |- derives ?C _ =>
      assert (S : derives C (Eq (Succ (Var 2)) (rename_term f i)))
        by (source_field [cell (Var 0) (Var 1);Succ (Var 2);Var 3] 1);
      assert (Dom : derives C (Eq (Var 3) (rename_term f ds)))
        by (source_field [cell (Var 0) (Var 1);Succ (Var 2);Var 3] 2);
      assert (Tail : derives C (get (rename_term f T) (rename_term f W) (Var 0) (Var 2) (rename_term f ds))) end.
    { eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 2;Var 3]).
      - repeat split; auto using eq_reflexivity.
      - eapply (recursive_premise _ ArithmeticHereditaryProgram.get_successor R m T (Succ W)
          (invoke Positive [E;i;ds]) 0 Positive [Var 0;Var 2;Var 3]); [cbn;lia|reflexivity|apply here]. }
    eapply cast_agreement with (E:=cell (Var 0) (Var 1)) (i:=Succ (Var 2)) (ds:=rename_term f ds).
    + source_field [cell (Var 0) (Var 1);Succ (Var 2);Var 3] 0.
    + exact S.
    + apply eq_reflexivity.
    + eapply agree_old; [apply under;exact O|].
      eapply use_hyp; [|exact Tail].
      rewrite <-(prop_inst _ _ _ _ _ _ (Var 2)).
      eapply ArithmeticPrefixRules.use_row; [apply under;exact P|eapply right_equality;[exact S|apply reflexive]].
Defined.

Theorem lookup_agreement G W T R m V H E i ds q
 (Read : derives G (ArithmeticHereditaryFacts.model W R m T (Succ W)))
 (Obs : derives G (ObservationProgram.model V R m H))
 (D : derives G (get T W E i ds)) : derives G (agrees V H E i ds q).
Proof.
  assert (all : derives G (All (property W T V H ds q))).
  { apply ArithmeticStrongInduction.course_of_values.
    - apply bounded_all,bounded_imp; [apply fact_bounded|].
      apply bounded_imp; [constructor|apply bounded_and; apply bounded_imp; apply fact_bounded].
    - pose proof (renaming _ _ S Read) as R1; rewrite ArithmeticHereditaryFacts.model_rename in R1.
      pose proof (renaming _ _ S Obs) as O1; rewrite ArgumentSelection.model_rename in O1.
      apply all_intro,imp_intro.
      match goal with |- derives (?p::?C) _ => pose proof (here C p) as P end.
      assert (shape : past (property W T V H ds q) =
        before (property (sh W) (sh T) (sh V) (sh H) (sh ds) (sh q)) (Var 0)).
      { unfold past,insert; rewrite prop_rename; reflexivity. }
      pose proof (eq_rect _ (derives _) P _ shape) as P1.
      pose proof (renaming _ _ S P1) as P2; rewrite before_rename,prop_rename in P2.
      pose proof (renaming _ _ S (under _ (past (property W T V H ds q)) _ R1)) as R2.
      pose proof (renaming _ _ S (under _ (past (property W T V H ds q)) _ O1)) as O2.
      rewrite ArithmeticHereditaryFacts.model_rename in R2; rewrite ArgumentSelection.model_rename in O2.
      apply all_intro,imp_intro,imp_intro; eapply one_step;
        [do 2 apply under;exact R2|do 2 apply under;exact O2|do 2 apply under;exact P2|apply here]. }
  pose proof (all_elim _ _ i all) as B; rewrite prop_inst in B; eapply use_hyp; eassumption.
Qed.

Print Assumptions lookup_agreement.

(** An inserted declaration leaves indices below its depth fixed and increments
    the others. Both reads use the same witness-domain membership table. *)
Theorem insertion G W T Y U B I R m V H E F i k ds q
 (Old : derives G (ArithmeticHereditaryFacts.model W R m T (Succ W)))
 (New : derives G (ArithmeticHereditaryFacts.model Y R m U (Succ Y)))
 (Ins : derives G (ArithmeticEnvironmentInsertionProgram.model B I (Succ B)))
 (Obs : derives G (ObservationProgram.model V R m H))
 (Room : derives G (Le (ArithmeticEnvironmentLookupShiftConstruction.limit W) Y))
 (Depth : derives G (Le k W)) (Env : derives G (Le F W))
 (Edge : derives G (ArithmeticEnvironmentInsertionProgram.fact I (Succ B) k E F))
 (Read : derives G (get T W E i ds))
 (Seen : derives G (look H V E i q)) :
 derives G (And
   (Imp (Le (Succ i) k) (Imp (Le (invoke Lookup [F;i;q]) V) (look H V F i q)))
   (Imp (Le k i) (Imp (Le (invoke Lookup [F;Succ i;q]) V) (look H V F (Succ i) q)))).
Proof.
  pose proof (ArithmeticEnvironmentInsertionLookup.lookup_transport G W R m T B I Y U
    k E F i ds Old New Ins Room Depth Env Edge Read) as Shift.
  pose proof (lookup_agreement G W T R m V H E i ds q Old Obs Read) as A.
  assert (D : derives G (allowed H V ds q)).
  { eapply forward; [eapply imp_elim; [exact A|apply reflects; exact (and_left _ _ _ Seen)]|exact Seen]. }
  apply and_intro; apply imp_intro.
  - assert (N : derives (Le (Succ i) k :: G) (get U Y F i ds)).
    { eapply imp_elim; [apply under; exact (and_left _ _ _ Shift)|apply here]. }
    pose proof (lookup_agreement _ Y U R m V H F i ds q (under _ _ _ New) (under _ _ _ Obs) N) as C.
    apply imp_intro; eapply backward; [eapply imp_elim; [apply under;exact C|apply here]|do 2 apply under;exact D].
  - assert (N : derives (Le k i :: G) (get U Y F (Succ i) ds)).
    { eapply imp_elim; [apply under; exact (and_right _ _ _ Shift)|apply here]. }
    pose proof (lookup_agreement _ Y U R m V H F (Succ i) ds q (under _ _ _ New) (under _ _ _ Obs) N) as C.
    apply imp_intro; eapply backward; [eapply imp_elim; [apply under;exact C|apply here]|do 2 apply under;exact D].
Qed.

Print Assumptions insertion.
