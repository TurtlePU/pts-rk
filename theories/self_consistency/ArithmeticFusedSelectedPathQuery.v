(** The typed source of a physical query at its local cutoff. All roles
    share the original rooted occurrence, normalized application typing,
    and guarded paired copy. The operand role has its own product type. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticClauseFormula ArithmeticDomainSyntax ArithmeticOffsetContextData
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticTypedOffsetPrefix ArithmeticSelectedStampProgram ArithmeticSelectedStampStorage
 ArithmeticStampCopyProgram ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces
 ArithmeticRankedRedexProgram ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticApplicationGradeDecoration ArithmeticOccurrenceCopyDescent
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedContext ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticBinaryConstructors ArithmeticTypedVariable.
Module ArithmeticFusedSelectedPathQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation pos:=ArithmeticFusedSelectedContext.position.
Local Abbreviation path:=ArithmeticFusedSelectedPath.reached. Local Abbreviation room:=ArithmeticFusedSelectedPath.capacity. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation code:=ArithmeticFusedSelectedQuery.code. Local Abbreviation data:=ArithmeticFusedSelectedSpineSyntax.data. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation vals:=ArithmeticFusedSelectedQuerySource.values. Local Abbreviation marks:=ArithmeticFusedSelectedQuerySource.labels. Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=(binary TPi). Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Inductive role:=Function | Argument | Caller.
Definition name r (s:fs):=match r with Function=>code Zero(s 31)(s 17)(s 19)(data s 3)(data s 5)
 |Argument=>code Zero(s 31)(s 18)(s 20)(s 25)(s 27)|Caller=>code(Succ Zero)(s 31)(vals s)(marks s)(data s 3)(data s 5)end.
Definition whole X P (w s:fs):=let old:=app(s 0)(s 1) in let stamp:=label(data s) in let N:=s 28 in let E:=s 29 in let k:=s 30 in
 And(path(w 14)(room(width X w))(w 1)(w 12)(w 13)E k old stamp)
 (And(orig X N E(s 0)(s 1)(s 2)(data s))(pos X P w N E k(s 31)(s 32)old stamp(vals s)(marks s))).
Definition required X (s:fs):=And(Eq(data s 0)(pi(s 22)(s 23)))(grades(obs X)(s 28)(s 29)(s 22)(s 23)(s 24)(s 25)(s 26)(s 27)).
Definition matrix X P w r k s:=And(Eq k(name r s))(And(whole X P w s)(match r with Argument=>required X s|_=>Eq Zero Zero end)).
Lemma position_sub X P w N E k n x t l u b f:subst_formula f(pos X P w N E k n x t l u b)=
 pos(sub f X)(sp f P)(ss f w)(st f N)(st f E)(st f k)(st f n)(st f x)(st f t)(st f l)(st f u)(st f b).
Proof. unfold pos,ArithmeticFusedSelectedContext.state,ArithmeticSelectedStampStorage.sel,ArithmeticOccurrenceCopyDescent.move,
 ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;cbn [subst_formula subst_term];rewrite ArithmeticTypedOffsetPrefix.state_subst,
 ArithmeticOffsetShiftCoherenceSetup.renamed_subst,ArithmeticSelectedStampProgram.selected_subst,ArithmeticCheckerFacts.fact_subst,ArithmeticStampCopyProgram.copied_subst;reflexivity. Qed.
Lemma name_ren r s f:rn f(name r s)=name r(rr f s).
Proof. destruct r;unfold name,vals,marks,ArithmeticRankedRedexProgram.app_stamp;rewrite ArithmeticFusedSelectedQueryTable.code_ren;
 rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticCallSyntax.pair_rename,?ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma name_sub r s f:st f(name r s)=name r(ss f s).
Proof. destruct r;unfold name,vals,marks,code,ArithmeticRankedRedexProgram.app_stamp;rewrite ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];
 rewrite ?ArithmeticOffsetContextData.binary_subst,?ArithmeticCallSyntax.pair_subst,?ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma whole_ren X P w s f:rename_formula f(whole X P w s)=whole(ren f X)(rp f P)(rr f w)(rr f s).
Proof. unfold whole,room,ArithmeticFusedSelectedPath.key,marks,vals,ArithmeticRankedRedexProgram.app_stamp;cbn [rename_formula];
 rewrite ArithmeticFusedSelectedPath.reached_ren,ArithmeticCallSyntax.invoke_rename,ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticFusedSelectedContext.position_ren,
 !ArithmeticBinaryConstructors.binary_rename,!ArithmeticFusedSelectedSpineSyntax.label_ren,!ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma whole_sub X P w s f:subst_formula f(whole X P w s)=whole(sub f X)(sp f P)(ss f w)(ss f s).
Proof. unfold whole,room,ArithmeticFusedSelectedPath.key,marks,vals,ArithmeticRankedRedexProgram.app_stamp;cbn [subst_formula];
 rewrite ArithmeticFusedSelectedPath.reached_sub,ArithmeticCallSyntax.invoke_subst,ArithmeticFusedSelectedSpineSyntax.orig_sub,position_sub,
 !ArithmeticOffsetContextData.binary_subst,!ArithmeticFusedSelectedSpineSyntax.label_sub,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma required_ren X s f:rename_formula f(required X s)=required(ren f X)(rr f s).
Proof. unfold required;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren;reflexivity. Qed.
Lemma required_sub X s f:subst_formula f(required X s)=required(sub f X)(ss f s).
Proof. unfold required,grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;cbn [subst_formula];rewrite !ArithmeticOffsetContextData.binary_subst,!ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticCheckerFacts.fact_subst;unfold unary;rewrite !ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma matrix_ren X P w r k s f:rename_formula f(matrix X P w r k s)=matrix(ren f X)(rp f P)(rr f w)r(rn f k)(rr f s).
Proof. destruct r;unfold matrix;cbn [rename_formula];rewrite name_ren,whole_ren,?required_ren;reflexivity. Qed.
Lemma matrix_sub X P w r k s f:subst_formula f(matrix X P w r k s)=matrix(sub f X)(sp f P)(ss f w)r(st f k)(ss f s).
Proof. destruct r;unfold matrix;cbn [subst_formula];rewrite name_sub,whole_sub,?required_sub;reflexivity. Qed.
Lemma matrix_ext X P w v r k s t (W:forall i,w i=v i)(H:forall i,i<33->s i=t i):matrix X P w r k s=matrix X P v r k t.
Proof.
 destruct r;unfold matrix,name,whole,required,vals,marks,pos,ArithmeticFusedSelectedContext.state,width,
 ArithmeticFusedSelectedQuerySource.box,ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,
 orig,ArithmeticApplicationGradeDecoration.typed,ArithmeticNormalizedApplicationOrigin.parts,ArithmeticApplicationGradeDecoration.marked,label,data;
 repeat rewrite W;repeat rewrite H by lia;reflexivity.
Qed.
Lemma matrix_bounded X P w r k s:bounded(matrix X P w r k s).
Proof. destruct r;unfold matrix,whole,required,grades,ArithmeticWorkerBodyLabelledLambda.sorted;
 repeat first[apply ArithmeticFusedSelectedSpineSyntax.orig_bounded|apply ArithmeticFusedSelectedContext.position_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|apply bounded_eq]. Qed.
End ArithmeticFusedSelectedPathQuery.
Print Assumptions ArithmeticFusedSelectedPathQuery.matrix_bounded.
