(** Shared assembly of two existential child certificates. The literal
    constructor determines its budget; both child counts are retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax
 ArithmeticNeutralTraceOutput ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax
 ArithmeticStandardTraceBinders ArithmeticStandardTraceNeutral.
Module ArithmeticStandardTraceJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup
 ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax.
Definition cost_budget q p j:=match q with AppNode=>Succ (Add p j)|_=>Succ p end.
Definition neutral q x:=match q with AppNode=>Not (ArithmeticTypedEnvironmentSyntax.lambda x)|_=>Eq Zero Zero end.
Definition guards P q i p n b x j k:=And (conditions P) (And (Le (Succ i) (seed P))
 (And (Le (cost_budget q p j) (seed P)) (And (Le (Add j k) (seed P)) (And (Le i p)
 (And (fact (target_syntax_table P) (Succ (target_syntax_bound P)) Scope [next q n;b]) (neutral q x)))))).
Definition point P i n a p j x da:=ArithmeticNeutralTraceOutput.point (seed P) (trace_bound P) (trace_table P) (cost_bound P) (cost_table P) i n a p j x da.
Definition combined P q i p n a b x y j k:=prepared P (Succ i) n (binary (tag q) a b) (cost_budget q p j) (Add j k) (binary (tag q) x y).
Lemma guards_rename P q i p n b x j k f : rename_formula f (guards P q i p n b x j k)=
 guards (rename_parameters f P) q (rename_term f i) (rename_term f p) (rename_term f n) (rename_term f b) (rename_term f x) (rename_term f j) (rename_term f k).
Proof. unfold guards,neutral,Not;cbn [rename_formula rename_term];rewrite conditions_rename,fact_rename;cbn [map];rewrite next_rename;
 destruct q;cbn [cost_budget rename_term rename_formula];rewrite ?ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Lemma point_rename P i n a p j x da f : rename_formula f (point P i n a p j x da)=
 point (rename_parameters f P) (rename_term f i) (rename_term f n) (rename_term f a) (rename_term f p) (rename_term f j) (rename_term f x) (rename_term f da).
Proof. unfold point;rewrite ArithmeticNeutralTraceOutput.point_rename;reflexivity. Qed.
Lemma combined_rename P q i p n a b x y j k f : rename_formula f (combined P q i p n a b x y j k)=
 combined (rename_parameters f P) q (rename_term f i) (rename_term f p) (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f x) (rename_term f y) (rename_term f j) (rename_term f k).
Proof. unfold combined;rewrite prepared_rename;cbn [rename_term];rewrite !binary_rename;destruct q;reflexivity. Qed.
Definition value G P q i p n a b x y j k da db (HG:derives G (guards P q i p n b x j k))
 (HA:derives G (point P i n a p j x da)) (HB:derives G (point P i (next q n) b p k y db)) :
 derives G (combined P q i p n a b x y j k).
Proof.
 pose proof (and_left _ _ _ HG) as HC.
 pose proof (and_right _ _ _ HG) as H1;pose proof (and_left _ _ _ H1) as HI.
 pose proof (and_right _ _ _ H1) as H2;pose proof (and_left _ _ _ H2) as HQ.
 pose proof (and_right _ _ _ H2) as H3;pose proof (and_left _ _ _ H3) as HJ.
 pose proof (and_right _ _ _ H3) as H4;pose proof (and_left _ _ _ H4) as HP.
 pose proof (and_right _ _ _ H4) as H5;pose proof (and_left _ _ _ H5) as HS;pose proof (and_right _ _ _ H5) as HL.
 destruct q.
 - eapply (ArithmeticStandardTraceBinders.value _ _ false);
   [exact HC|exact HI|exact HQ|exact HJ|
    eapply and_left;eapply and_right;exact HA|eapply and_left;eapply and_right;exact HB|
    eapply and_left;exact HA|eapply and_left;exact HB|eapply and_right;eapply and_right;exact HA|eapply and_right;eapply and_right;exact HB].
 - eapply (ArithmeticStandardTraceBinders.value _ _ true);
   [exact HC|exact HI|exact HQ|exact HJ|
    eapply and_left;eapply and_right;exact HA|eapply and_left;eapply and_right;exact HB|
    eapply and_left;exact HA|eapply and_left;exact HB|eapply and_right;eapply and_right;exact HA|eapply and_right;eapply and_right;exact HB].
 - eapply ArithmeticStandardTraceNeutral.value;
   [exact HC|exact HP|exact HQ|exact HJ|exact HS|exact HL|
    eapply and_left;eapply and_right;exact HA|eapply and_left;eapply and_right;exact HB|
    eapply and_left;exact HA|eapply and_left;exact HB|eapply and_right;eapply and_right;exact HA|eapply and_right;eapply and_right;exact HB].
Defined.
Definition right G P q i p n a b x y j k da (HG:derives G (guards P q i p n b x j k))
 (HA:derives G (point P i n a p j x da)) (HB:derives G (prepared P i (next q n) b p k y)) :
 derives G (combined P q i p n a b x y j k).
Proof.
 pose proof (renaming _ _ S HG) as PG;rewrite guards_rename in PG.
 pose proof (renaming _ _ S HA) as PA;rewrite point_rename in PA.
 eapply ex_elim;[exact HB|]. unfold shift_formula;rewrite combined_rename.
 eapply value;[apply under;exact PG|apply under;exact PA|].
 unfold point;rewrite <-next_rename;eapply and_right;apply here.
Defined.
Definition join G P q i p n a b x y j k (HG:derives G (guards P q i p n b x j k))
 (HA:derives G (prepared P i n a p j x)) (HB:derives G (prepared P i (next q n) b p k y)) :
 derives G (combined P q i p n a b x y j k).
Proof.
 pose proof (renaming _ _ S HG) as PG;rewrite guards_rename in PG.
 pose proof (renaming _ _ S HB) as PB;rewrite prepared_rename,next_rename in PB.
 eapply ex_elim;[exact HA|]. unfold shift_formula;rewrite combined_rename.
 eapply right;[apply under;exact PG|eapply and_right;apply here|apply under;exact PB].
Defined.
End ArithmeticStandardTraceJoin.
Print Assumptions ArithmeticStandardTraceJoin.join.
