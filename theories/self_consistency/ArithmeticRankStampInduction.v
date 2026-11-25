(** Bounded course-of-values induction in EA on the unannotated source code
    of the grade decoration. The grade request has six local witness fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticRankStampRequest ArithmeticRankStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticRankStampInduction.
Import ArithmeticEquality.ArithmeticEquality ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticRankStampWitness.ArithmeticRankStampWitness
 ArithmeticRankStampRequest.ArithmeticRankStampRequest.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Definition fields (n D T g A B a i b j:term) (v:nat):=match v with 0=>n|1=>D|2=>T|3=>g|4=>A|5=>B|6=>a|7=>i|8=>b|_=>j end.
Definition input P t (s:fs):=And (normal P (s 0) t) (And (typing P (s 0) (s 1) t (s 2))
 (request P (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9))).
Definition point P Z t (s:fs):=Imp (input P t s) (output P Z (s 0) t (s 3)).
Definition row P Z t:=alls 10 (width P) (point (up_parameters 10 P) (up 10 Z) (up 10 t) Var).
Definition property P Z:=row (rename_parameters S P) (shift_term Z) (Var 0).
Definition prior P Z t:=before (property P Z) t.
Lemma input_ren P t s f:rename_formula f (input P t s)=input (rename_parameters f P) (rename_term f t) (ren f s).
Proof. unfold input;cbn [rename_formula];rewrite normal_rename,typing_rename,request_rename;reflexivity. Qed.
Lemma point_ren P Z t s f:rename_formula f (point P Z t s)=point (rename_parameters f P) (rename_term f Z) (rename_term f t) (ren f s).
Proof. unfold point;cbn [rename_formula];rewrite input_ren,output_ren;reflexivity. Qed.
Lemma point_sub P Z t s f:subst_formula f (point P Z t s)=point (subst_parameters f P) (subst_term f Z) (subst_term f t) (sub f s).
Proof. unfold point,input;cbn [subst_formula];rewrite normal_subst,typing_subst,request_subst,output_sub;reflexivity. Qed.
Lemma row_ren P Z t f:rename_formula f (row P Z t)=row (rename_parameters f P) (rename_term f Z) (rename_term f t).
Proof. unfold row;rewrite all_block_rename,point_ren,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma row_sub P Z t f:subst_formula f (row P Z t)=row (subst_parameters f P) (subst_term f Z) (subst_term f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst P Z t:inst t (property P Z)=row P Z t.
Proof. unfold inst,property;rewrite row_sub,parameters_inst,instantiate_shift_term;reflexivity. Qed.
Lemma property_ren P Z f:rename_formula (lift_rename f) (property P Z)=property (rename_parameters f P) (rename_term f Z).
Proof. unfold property;rewrite row_ren,parameters_shift,rename_shift;reflexivity. Qed.
Lemma prior_ren P Z t f:rename_formula f (prior P Z t)=prior (rename_parameters f P) (rename_term f Z) (rename_term f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Definition use G P Z t s (R:derives G (row P Z t)) (C:forall i,i<10->derives G (Le (s i) (width P)))
 (I:derives G (input P t s)):derives G (output P Z (s 0) t (s 3)).
Proof. pose proof (ArithmeticUniversalBlocks.assigned 10 G (width P) _ s C R) as F.
 rewrite point_sub,parameters_assign,!assign_up in F;exact (imp_elim _ _ _ F I). Defined.
Definition child G P Z t u s (R:derives G (prior P Z t)) (LT:derives G (Le (Succ u) t))
 (C:forall i,i<10->derives G (Le (s i) (width P))) (I:derives G (input P u s)):derives G (output P Z (s 0) u (s 3)).
Proof. pose proof (ArithmeticPrefixRules.use_row _ _ t u R LT) as F;rewrite property_inst in F;exact (use _ _ _ _ _ F C I). Defined.
Definition step G P Z:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall t s,
 derives K (prior (rename_parameters f P) (rename_term f Z) t)->
 (forall i,i<10->derives K (Le (s i) (width (rename_parameters f P))))->
 derives K (input (rename_parameters f P) t s)->derives K (output (rename_parameters f P) (rename_term f Z) (s 0) t (s 3)).
Theorem all_rows G P Z (go:step G P Z):derives G (All (property P Z)).
Proof.
 apply ArithmeticStrongInduction.course_of_values.
 - apply alls_bounded;unfold point,input;repeat first [apply output_bounded|apply request_bounded|apply normal_bounded|apply typing_bounded|constructor].
 - apply all_intro,imp_intro,introduce,imp_intro.
   set (f:=fun i:nat=>S (10+i)).
   match goal with |-derives ?K _=>assert (m:ArithmeticFusedZeroFrameWitnesses.move G K f) end.
   { intros X H;apply under;pose proof (renaming _ _ S H) as F.
     pose proof (push 10 (width (rename_parameters S P)) _ _ (under _ (past (property P Z)) _ F)) as T.
     unfold raise in T;rewrite ArithmeticDomainSyntax.rename_formula_comp in T;exact T. }
   assert (qp:up_parameters 10 (rename_parameters S P)=rename_parameters f P).
   { unfold up_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro x;rewrite rename_term_comp;reflexivity. }
   assert (qz:up 10 (shift_term Z)=rename_term f Z) by (unfold up,shift_term;rewrite rename_term_comp;reflexivity).
   specialize (go _ f m (up 10 (Var 0)) Var);rewrite <-qp,<-qz in go;apply go.
   + apply under. change (derives (context 10 (width (rename_parameters S P)) (past (property P Z)::map shift_formula G))
       (prior (rename_parameters (fun i=>10+i) (rename_parameters S P)) (rename_term (fun i=>10+i) (shift_term Z)) (rename_term (fun i=>10+i) (Var 0)))).
     rewrite <-prior_ren;apply (push 10 (width (rename_parameters S P))).
     unfold prior;rewrite <-property_ren;apply here.
   + intros i H;apply under;exact (ArithmeticClauseAssignments.variable_bound 10 (width (rename_parameters S P)) _ i H).
   + apply here.
Qed.
End ArithmeticRankStampInduction.
Print Assumptions ArithmeticRankStampInduction.all_rows.
