(** Numeral decoding, insertion of an environment cell, and construction of
    the actual CVar observation in the finite object checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticFactTransport
  ArithmeticCallSyntax ArithmeticRelativeHornConstruction ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticArgumentPruning
  ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticIndexBump
  ArithmeticHereditaryFacts ArithmeticEnvironmentInsertionProgram ArithmeticEnvironmentLookupShiftConstruction
  ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticSubstitutionVariableValues
  ArithmeticSubstitutionNodeView ArithmeticBinaryConstructors ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases ArgumentSelection
  VariableCut LookupAgreement LookupSpine.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCallBounds.ArithmeticCallBounds.
Local Abbreviation varcode := (unary TVar).
Local Abbreviation cv := (atom CVar).
Local Abbreviation cell := (binary GExtend).
Local Abbreviation rn := rename_term.

Definition change_subject G V H a E x y q d (E0:derives G (Eq x y))
  (D:derives G (observes V H a E x q d)) : derives G (observes V H a E y q d).
Proof. eapply (ArithmeticFactTransport.transport _ _ _ _ [a;E;x;q;d]);[|exact D];repeat split;auto using eq_reflexivity. Defined.

Definition write_variable G V R m H a E c i q
  (M:derives G (ObservationProgram.model V R m H))
  (N:derives G (fact R m Natural [c;i]))
  (L:derives G (fact H (Succ V) Lookup [E;i;q]))
  (Pay:derives G (Le (invoke Tree [a;E;varcode c;q;cv]) V)) :
  derives G (observes V H a E (varcode c) q cv).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G program var_rule 1 V R m H (Succ V)
    (fun z=>nth z [a;E;c;q;i] Zero));[reflexivity|exact M| |apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone,Pay].
  - intros [|[|[|[|[|z]]]]] J;try (cbn in J;lia).
    + eapply transitive;[exact (call_field G Tree [a;E;varcode c;q;cv] 0)|exact Pay].
    + apply reflects;exact (field_bound _ _ _ Lookup [E;i;q] 0 L).
    + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|
        eapply transitive;[exact (call_field G Tree [a;E;varcode c;q;cv] 2)|exact Pay]].
    + apply reflects;exact (field_bound _ _ _ Lookup [E;i;q] 2 L).
    + apply reflects;exact (field_bound _ _ _ Lookup [E;i;q] 1 L).
  - change (derives G (And (inst (invoke Lookup [E;i;q]) (ArithmeticHornInstanceSyntax.predicate H (Succ V))) (Eq Zero Zero))).
    rewrite ArithmeticHornInstanceSyntax.predicate_inst;apply and_intro;[exact L|apply eq_reflexivity].
  - change (derives G (And (inst (invoke Natural [c;i]) (ArithmeticHornInstanceSyntax.predicate R m)) (Eq Zero Zero))).
    rewrite ArithmeticHornInstanceSyntax.predicate_inst;apply and_intro;[exact N|apply eq_reflexivity].
Defined.

(** Cut at an arbitrary decoded index. The observed argument may be any term;
    the existential is inhabited by the selected child of the given bank. *)
Theorem selected G W R V H L T a old dest c k arg out xs q db ds
 (Raw:derives G (model W R (Succ W))) (Obs:derives G (ObservationProgram.model V R (Succ W) H))
 (Reader:derives G (ArithmeticHereditaryFacts.model L R (Succ W) T (Succ L)))
 (Read:derives G (fact T (Succ L) Positive [old;k;xs]))
 (N:derives G (fact R (Succ W) Natural [c;k]))
 (S0:derives G (fact R (Succ W) Substitute [k;arg;varcode c;out]))
 (Body:derives G (observes V H a old (varcode c) q db))
 (Bank:derives G (fact H (Succ V) Children [a;dest;arg;xs;ds])) :
 derives G (found V H a dest out q).
Proof.
  pose (lookup:=VariableCut.read_variable _ _ _ _ _ _ _ _ _ _ _ Raw Obs N Body).
  pose (A:=LookupAgreement.lookup_agreement _ _ _ _ _ _ _ _ _ _ q Reader Obs Read).
  pose (allowed:=forward _ _ _ (imp_elim _ _ _ A (reflects _ _ _ (and_left _ _ _ lookup))) lookup).
  pose (Y:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ Raw N S0).
  eapply ArgumentSelection.select_argument;[exact Obs|exact allowed|].
  eapply (ArithmeticFactTransport.transport _ _ _ _ [a;dest;arg;xs;ds]);[|exact Bank].
  repeat split;first [apply eq_reflexivity|apply symmetry;exact Y|exact tt].
Defined.

Definition extension G J f := forall A,derives G A->derives J (rename_formula f A).
Definition enter G n W A : extension G (A::ArithmeticBoundedQuantifierBlocks.context n W G) (fun i=>n+i).
Proof. intros Z D;apply under;exact (ArithmeticBoundedQuantifierBlocks.push n W G Z D). Defined.
Definition shift_view G W R k c i y goal
 (M:derives G (model W R (Succ W))) (N:derives G (fact R (Succ W) Natural [c;i]))
 (S0:derives G (fact R (Succ W) Shift [k;varcode c;y]))
 (use:forall J f b j, extension G J f ->
   derives J (Eq (rn f y) (varcode b)) -> derives J (fact (rn f R) (Succ (rn f W)) Natural [b;j])->
   derives J (ArithmeticIndexBump.bump (rn f k) (rn f i) j)-> derives J (rename_formula f goal)) :
 derives G goal.
Proof.
  pose proof (ArithmeticShiftIndexView.variable_view _ _ _ _ _ _ _ M N S0) as X.
  unfold ArithmeticShiftIndexViewSyntax.result in X;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact X].
  eapply (use _ _ (Var 1) (Var 0));[apply enter|eapply and_left,here|eapply and_left,and_right,here|eapply and_right,and_right,here].
Defined.

(** A single head ceiling for every Tree and Lookup built on the path. *)
Definition limit W := Add (invoke Lookup [W;W;W]) (invoke Tree [W;W;W;W;cv]).
Lemma limit_rename W f : rn f (limit W)=limit (rn f W).
Proof. unfold limit;cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Ltac mono := repeat first [assumption|apply ArithmeticOrderDeductions.reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Definition lookup_price G W V E i q (L:derives G (Le (limit W) V))
  (A:derives G (Le E W)) (B:derives G (Le i W)) (C:derives G (Le q W)) : derives G (Le (invoke Lookup [E;i;q]) V).
Proof. eapply transitive;[|exact L];eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];mono. Defined.
Definition tree_price G W V a E t q (L:derives G (Le (limit W) V))
  (A:derives G (Le a W)) (B:derives G (Le E W)) (C:derives G (Le t W)) (D:derives G (Le q W)) :
  derives G (Le (invoke Tree [a;E;t;q;cv]) V).
Proof. eapply transitive;[|exact L];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];mono. Defined.

Lemma obs_rename V H a E t q d f : rename_formula f (observes V H a E t q d)=
  observes (rn f V) (rn f H) (rn f a) (rn f E) (rn f t) (rn f q) (rn f d).
Proof. unfold observes;rewrite fact_rename;reflexivity. Qed.
Ltac moved mv h :=
  let z:=fresh "moved" in pose proof (mv _ h) as z;
  rewrite ?obs_rename,?ArgumentSelection.model_rename,?ArithmeticCheckerFacts.model_rename,?fact_rename in z;
  cbn [rename_formula rename_term map] in z;
  rewrite ?fact_rename,?limit_rename,?ArithmeticCallSyntax.invoke_rename,?ArithmeticArgumentPruning.unary_rename,
    ?ArithmeticBinaryConstructors.binary_rename in z;cbn [map rename_term] in z;exact z.

Definition bumped_lookup G V H F i k j q (Policy:derives G (And
   (Imp (Le (Succ i) k) (Imp (Le (invoke Lookup [F;i;q]) V) (fact H (Succ V) Lookup [F;i;q])))
   (Imp (Le k i) (Imp (Le (invoke Lookup [F;Succ i;q]) V) (fact H (Succ V) Lookup [F;Succ i;q])))))
   (bump:derives G (ArithmeticIndexBump.bump k i j))
   (pay:derives G (Le (invoke Lookup [F;j;q]) V)) : derives G (fact H (Succ V) Lookup [F;j;q]).
Proof.
  eapply or_elim;[exact bump| |].
  all:match goal with |- derives (?A::?J) _ => pose proof (and_right _ _ _ (here J A)) as E end.
  all:let idx:=lazymatch type of E with derives _ (Eq _ ?v)=>v end in
      let C:=lazymatch type of E with derives ?C _=>C end in
      assert (fields:ArithmeticFactTransport.fields C [F;j;q] [F;idx;q]) by
        (repeat split;first [exact E|apply eq_reflexivity|exact tt]);
      eapply (ArithmeticFactTransport.transport _ _ _ _ [F;idx;q]);
        [repeat split;first [apply eq_reflexivity|apply symmetry;exact E|exact tt]|].
  all:eapply imp_elim;[eapply imp_elim;[first [apply under;exact (and_left _ _ _ Policy)|apply under;exact (and_right _ _ _ Policy)]|eapply and_left,here]|].
  all:eapply left_equality;[exact (ArithmeticFactTransport.call_equal _ Lookup _ _ fields)|apply under;exact pay].
Defined.

Theorem insertion_witness G W R V H C T Y U B I E F k c i y a q d xs
 (Raw:derives G (model W R (Succ W))) (Obs:derives G (ObservationProgram.model V R (Succ W) H))
 (Old:derives G (ArithmeticHereditaryFacts.model C R (Succ W) T (Succ C)))
 (New:derives G (ArithmeticHereditaryFacts.model Y R (Succ W) U (Succ Y)))
 (Ins:derives G (ArithmeticEnvironmentInsertionProgram.model B I (Succ B)))
 (Budget:derives G (Le (ArithmeticEnvironmentLookupShiftConstruction.limit C) Y))
 (K:derives G (Le k C)) (EF:derives G (Le F C))
 (Edge:derives G (ArithmeticEnvironmentInsertionProgram.fact I (Succ B) k E F))
 (Read:derives G (fact T (Succ C) Positive [E;i;xs]))
 (Num:derives G (fact R (Succ W) Natural [c;i]))
 (Sh:derives G (fact R (Succ W) Shift [k;varcode c;y]))
 (Witness:derives G (observes V H a E (varcode c) q d))
 (Room:derives G (Le (limit W) V))
 (A:derives G (Le a W)) (F0:derives G (Le F W)) (Q:derives G (Le q W)) :
 derives G (observes V H a F y q cv).
Proof.
  pose (old:=VariableCut.read_variable _ _ _ _ _ _ _ _ _ _ _ Raw Obs Num Witness).
  pose (pol:=LookupAgreement.insertion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Old New Ins Obs Budget K EF Edge Read old).
  pose (yb:=reflects _ _ _ (field_bound _ _ _ Shift [k;varcode c;y] 2 Sh)).
  eapply shift_view;[exact Raw|exact Num|exact Sh|].
  intros J f b j mv Ey Nj bj;rewrite obs_rename;cbn [rename_term].
  apply (change_subject _ _ _ _ _ _ _ _ _ (symmetry _ _ _ Ey)),write_variable with (i:=j) (R:=rn f R) (m:=Succ (rn f W)).
  - moved mv Obs.
  - exact Nj.
  - eapply bumped_lookup;[moved mv pol|exact bj|].
    eapply lookup_price;[moved mv Room|moved mv F0|apply reflects;exact (field_bound _ _ _ Natural [b;j] 1 Nj)|moved mv Q].
  - eapply tree_price;[moved mv Room|moved mv A|moved mv F0|eapply left_equality;[exact Ey|moved mv yb]|moved mv Q].
Qed.
Print Assumptions selected.
Print Assumptions insertion_witness.
