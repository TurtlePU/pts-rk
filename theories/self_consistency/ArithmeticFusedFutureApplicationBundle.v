(** A bounded package of the five actual computed children. The temporary
    binder's worker tables disappear from the interface; its returned shift
    and all ten output witnesses are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureApplicationInputs.
Module ArithmeticFusedFutureApplicationBundle.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs
 ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation point:=ArithmeticFusedFutureGuardedResult.point.
Local Abbreviation qren:=ArithmeticFusedFutureGuardedWorld.ren.
Local Abbreviation qsub:=ArithmeticFusedFutureGuardedWorld.sub.
Local Abbreviation qup:=ArithmeticFusedFutureGuardedWorld.up0.
Definition child P A Y H0:=Parameters (construction P) (maps P) (prefixes P) (source P) (target P) (ceiling P) (width P)
 (Succ (arity P)) (binary GExtend (domain P) A) (Succ (depth P)) (binary GExtend (context P) Y) (ArithmeticLiftedEnvironmentSyntax.lifted H0).
Lemma child_ren P A Y H0 f:ren f (child P A Y H0)=child (ren f P) (rename_term f A) (rename_term f Y) (rename_term f H0).
Proof. destruct P;reflexivity. Qed.
Lemma child_sub P A Y H0 f:sub f (child P A Y H0)=child (sub f P) (subst_term f A) (subst_term f Y) (subst_term f H0).
Proof. destruct P;reflexivity. Qed.
Definition number i:=match i with Domain=>0|Range=>1|Function=>2|Argument=>3|Classifier=>4 end.
Definition kind i:=match i with 0=>Domain|1=>Range|2=>Function|3=>Argument|_=>Classifier end.
Lemma number_kind i:i<5->number (kind i)=i.
Proof. intros hi;destruct i as [|[|[|[|[|i]]]]];cbn;lia. Qed.
Definition act (f:term->term) (p:nat->term):=fun i=>f (p i).
Definition output P Q (p:nat->term) H0 (u V:nat->term) i:=point
 (match i with Range=>child P (p 0) (u 0) H0|_=>P end) Q
 (subject p i) (annotation p i) (u (number i)) (V (number i)).
Lemma subject_sub p i f:subst_term f (subject p i)=subject (act (subst_term f) p) i.
Proof. destruct i;reflexivity. Qed.
Lemma annotation_sub p i f:subst_term f (annotation p i)=annotation (act (subst_term f) p) i.
Proof. destruct i;reflexivity. Qed.
Lemma output_ren P Q p H0 u V i f:rename_formula f (output P Q p H0 u V i)=
 output (ren f P) (qren f Q) (act (rename_term f) p) (rename_term f H0) (act (rename_term f) u) (act (rename_term f) V) i.
Proof. unfold output;rewrite ArithmeticFusedFutureGuardedResult.point_ren,subject_ren,annotation_ren;
 destruct i;try reflexivity;rewrite child_ren;reflexivity. Qed.
Lemma output_sub P Q p H0 u V i f:subst_formula f (output P Q p H0 u V i)=
 output (sub f P) (qsub f Q) (act (subst_term f) p) (subst_term f H0) (act (subst_term f) u) (act (subst_term f) V) i.
Proof. unfold output;rewrite ArithmeticFusedFutureGuardedResult.point_sub,subject_sub,annotation_sub;
 destruct i;try reflexivity;rewrite child_sub;reflexivity. Qed.
Definition pack P Q p H0 u V:=And (ArithmeticSupportedLiftResult.shifted (target P) (env P) H0)
 (And (output P Q p H0 u V Domain) (And (output P Q p H0 u V Range)
 (And (output P Q p H0 u V Function) (And (output P Q p H0 u V Argument) (output P Q p H0 u V Classifier))))).
Lemma pack_ren P Q p H0 u V f:rename_formula f (pack P Q p H0 u V)=
 pack (ren f P) (qren f Q) (act (rename_term f) p) (rename_term f H0) (act (rename_term f) u) (act (rename_term f) V).
Proof. unfold pack;cbn [rename_formula];rewrite ArithmeticSupportedLiftResult.shifted_rename,!output_ren;reflexivity. Qed.
Lemma pack_sub P Q p H0 u V f:subst_formula f (pack P Q p H0 u V)=
 pack (sub f P) (qsub f Q) (act (subst_term f) p) (subst_term f H0) (act (subst_term f) u) (act (subst_term f) V).
Proof. unfold pack;cbn [subst_formula];rewrite ArithmeticSupportedLiftResult.shifted_subst,!output_sub;reflexivity. Qed.
Definition term_vars i:=Var (9-2*i).
Definition type_vars i:=Var (8-2*i).
Definition bundle P Q p B H0:=exists_block 10 B
 (pack (lift 10 P) (qup 10 Q) (act (up 10) p) (up 10 H0) term_vars type_vars).
Lemma bundle_ren P Q p B H0 f:rename_formula f (bundle P Q p B H0)=
 bundle (ren f P) (qren f Q) (act (rename_term f) p) (rename_term f B) (rename_term f H0).
Proof.
 unfold bundle;rewrite block_rename,pack_ren,lift_ren,ArithmeticFusedFutureGuardedWorld.ren_up,up_rename.
 unfold pack,output,subject,annotation,term_vars,type_vars,act;cbn [number];rewrite !up_rename;reflexivity.
Qed.
Lemma bundle_sub P Q p B H0 f:subst_formula f (bundle P Q p B H0)=
 bundle (sub f P) (qsub f Q) (act (subst_term f) p) (subst_term f B) (subst_term f H0).
Proof.
 unfold bundle;rewrite ArithmeticGroundHornSyntax.block_subst,pack_sub,lift_sub,ArithmeticFusedFutureGuardedWorld.sub_up,lifted_up.
 unfold pack,output,subject,annotation,term_vars,type_vars,act;cbn [number];rewrite !lifted_up;reflexivity.
Qed.
Definition result P Q p B H:=exists_block 1 H (bundle (lift 1 P) (qup 1 Q) (act (up 1) p) (up 1 B) (Var 0)).
Lemma result_ren P Q p B H f:rename_formula f (result P Q p B H)=
 result (ren f P) (qren f Q) (act (rename_term f) p) (rename_term f B) (rename_term f H).
Proof.
 unfold result;rewrite block_rename,bundle_ren,lift_ren,ArithmeticFusedFutureGuardedWorld.ren_up,up_rename.
 unfold bundle,pack,output,subject,annotation,act;cbn [number];rewrite !up_rename;reflexivity.
Qed.
Definition witnesses (u V:nat->term) i:=match i with
 |0=>V 4|1=>u 4|2=>V 3|3=>u 3|4=>V 2|5=>u 2|6=>V 1|7=>u 1|8=>V 0|_=>u 0 end.
Definition introduce_bundle G P Q p B H0 u V
 (bounds:forall i,i<5->derives G (And (Le (u i) B) (Le (V i) B)))
 (h:derives G (pack P Q p H0 u V)):derives G (bundle P Q p B H0).
Proof.
 unfold bundle;eapply (ArithmeticWitnessAssignments.witnesses _ 10 _ _ (witnesses u V)).
 - intros i hi;destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];try lia;cbn [witnesses];
   match goal with |-derives _ (Le (?xs ?j) _) =>
   first [exact (and_left _ _ _ (bounds j ltac:(lia)))|exact (and_right _ _ _ (bounds j ltac:(lia)))] end.
 - rewrite pack_sub,assign_params,ArithmeticFusedFutureGuardedWorld.sub_assign,assign_up.
   unfold pack,output,subject,annotation,act,term_vars,type_vars;cbn [number];rewrite !assign_up;exact h.
Defined.
Definition introduce G P Q p B H H0 u V (hb:derives G (Le H0 H))
 (bounds:forall i,i<5->derives G (And (Le (u i) B) (Le (V i) B)))
 (h:derives G (pack P Q p H0 u V)):derives G (result P Q p B H).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>H0)).
 - intros;exact hb.
 - rewrite bundle_sub,assign_params,ArithmeticFusedFutureGuardedWorld.sub_assign,assign_up.
   unfold bundle,pack,output,subject,annotation,act;cbn [number];rewrite !assign_up.
   exact (introduce_bundle G P Q p B H0 u V bounds h).
Defined.
End ArithmeticFusedFutureApplicationBundle.
Print Assumptions ArithmeticFusedFutureApplicationBundle.result_ren.
Print Assumptions ArithmeticFusedFutureApplicationBundle.introduce.
