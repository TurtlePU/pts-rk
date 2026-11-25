(** An original substitution of the raw operands reads to the endpoint of
    the stored normal-operand redex history whenever that endpoint is normal.
    The model for endpoint normality can be chosen independently. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses
 ArithmeticSourceSubstitutionPrefixPoint ArithmeticSourceSubstitutionPrefixModels ArithmeticSourceSubstitutionGreedyReadback
 ArithmeticGreedyBoundedEndpoint ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticConstructedStandardReadbackSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticTypedSourcePackets.
Module ArithmeticSourceSubstitutionRawReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation subrow:=ArithmeticSourceSubstitutionPrefixPoint.subrow.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation model_at:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation seed:=ArithmeticGreedyBoundedEndpoint.seed.
Local Abbreviation normalized_model:=ArithmeticNormalizedFacts.model.
Local Abbreviation charge:=ArithmeticSourceSubstitutionGreedyReadback.price.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition raw P (a:fs):=And (conditions P) (And (model (a 0) (a 1) (Succ(a 0))) (And (subrow (a 0) (a 1) (a 5) (a 7) (a 9))
 (And (read P (Succ(a 4)) (a 7) (a 11) (a 8)) (read P (a 4) (a 5) (a 12) (a 6))))).
Lemma raw_ren P a f:rename_formula f (raw P a)=raw (rename_parameters f P) (ren f a).
Proof. unfold raw,subrow,read;cbn [rename_formula];rewrite conditions_rename,model_rename,fact_rename,!ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Definition splice (a q:fs) y i:=match i with 2=>q 2|3=>q 1|10=>y|_=>a i end.
Definition price P a q J N r:=charge P (splice a q Zero) q J N r.
Lemma price_ren P a q J N r f:rename_term f (price P a q J N r)=price (rename_parameters f P)(ren f a)(ren f q)(rename_term f J)(rename_term f N)(rename_term f r).
Proof. unfold price;rewrite ArithmeticSourceSubstitutionGreedyReadback.price_ren;reflexivity. Qed.
Definition from_next G P a q J T N C u r L (D:derives G (raw P a)) (M:derives G (frame q)) (MJ:derives G (model J T (Succ J)))
 (MN:derives G (normalized_model N T (Succ J) C (Succ N))) (U:derives G (ArithmeticNormalizedFacts.fact C (Succ N) ArithmeticNormalizedProgram.Normal [a 4;u]))
 (H:derives G (next q (a 4) (a 8) (a 6) L r u)):derives G (out (price P a q J N r) (a 4)(a 9) u).
Proof.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,price_ren.
 match goal with |-derives (?X::?K) _=>assert (m:move G (X::K) S) by (intros x d;apply under,renaming;exact d);pose proof (and_right _ _ _ (here K X)) as h end.
 pose proof (m _ D) as d;rewrite raw_ren in d;pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm.
 pose (b:=splice (ren S a)(ren S q)(Var 0)).
 refine (ArithmeticSourceSubstitutionGreedyReadback.read _ (rename_parameters S P) b (ren S q) (shift_term J)(shift_term T)(shift_term N)(shift_term C)(shift_term u)(shift_term r) _ mm _ _ _ _).
 - unfold ArithmeticSourceSubstitutionPrefixModels.data;apply and_intro;[get d|apply and_intro;[get d|apply and_intro;[get d|apply and_intro;[get mm|apply and_intro;[get h|apply and_intro;get d]]]]].
 - carry m MJ model_rename. - carry m MN ArithmeticNormalizedFacts.model_rename. - get h. - carry m U ArithmeticNormalizedFacts.fact_rename.
Defined.
Definition bound P a q u r:=let Z:=model_at (seed (a 4) u) Zero Zero Zero Zero in price P a q (syntax_bound Z)(normal_bound Z) r.
Lemma bound_ren P a q u r f:rename_term f (bound P a q u r)=bound (rename_parameters f P) (ren f a)(ren f q)(rename_term f u)(rename_term f r).
Proof. unfold bound;rewrite price_ren;unfold model_at;cbn [syntax_bound normal_bound];rewrite ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypedModelSyntax.normal_limit_rename,ArithmeticGreedyBoundedEndpoint.seed_ren;reflexivity. Qed.
Theorem original G P a q Z u r L (D:derives G (raw P a)) (M:derives G (frame q)) (MZ:derives G (conditions Z)) (NF:derives G (normal Z (a 4) u))
 (H:derives G (next q (a 4)(a 8)(a 6) L r u)):derives G (out (bound P a q u r) (a 4)(a 9) u).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (seed (a 4) u));intros K f A F J T m _ _ _ _ mm.
 rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,bound_ren;rewrite ArithmeticGreedyBoundedEndpoint.seed_ren in mm.
 pose (N:=model_at (seed ((ren f a) 4)(rename_term f u)) A F J T).
 exact (from_next K (rename_parameters f P)(ren f a)(ren f q)(syntax_bound N) A (normal_bound N) F (rename_term f u)(rename_term f r)(rename_term f L)
 ltac:(carry m D raw_ren) ltac:(carry m M ArithmeticParallelPassObservation.frame_rename) (original_model _ _ mm)(normal_model _ _ mm)
 (ArithmeticGreedyBoundedEndpoint.recover _ (rename_parameters f Z) _ _ A F J T ltac:(carry m MZ conditions_rename) ltac:(carry m NF normal_rename) mm)
 ltac:(carry m H ArithmeticTypedSourceParallelContractum.next_rename)).
Qed.
End ArithmeticSourceSubstitutionRawReadback.
Print Assumptions ArithmeticSourceSubstitutionRawReadback.original.
