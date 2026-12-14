(** At an original variable-headed typed application, an actual substitution
    followed by a lifted pass exposing a lambda identifies the variable.
    Its operand cannot itself be that variable: its two types would be a
    product and that product's proper first subterm. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTreeDeductions ArithmeticCallCongruence ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingFunctionality ArithmeticNaturalModelRecovery ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes
 ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticLambdaCallOrigin
 ArithmeticSelectedLambdaComparison ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticLiftedPassFunctionality
 ArithmeticOriginalApplicationOccurrences ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticTypedOffsetPrefix
 ArithmeticFreshProductGrades ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicSelectedAlignment ArithmeticFusedSymbolicCopyGrade
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicApplicationGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation rn:=rename_term. Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Local Abbreviation swept:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation sm:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition numeral G box k c old x mark u b fp n A t z (M:derives G (cm box))(L:derives G (sm fp))
 (copy:derives G (move box k x mark (var c) old u b))(step:derives G (swept fp n u b (lam A t) z)):
 derives G (And (num box c k)(And (Eq u x)(Eq b mark))).
Proof.
 eapply (ArithmeticOccurrenceVariableAction.copy G box k x mark c old u b);[exact M|exact copy|].
 intros J f mv;split.
 - intros y raw deco;pose proof (mv _ L) as mm;unfold sm in mm;rewrite ArithmeticLiftedPassProgram.model_ren in mm.
   pose proof (mv _ step) as edge;rewrite ArithmeticLiftedPassFunctionality.seen_ren,ArithmeticBinaryConstructors.binary_rename in edge.
   assert (vv:derives J (swept (rs f fp)(rn f n)(var y)(rn f b)(lam (rn f A)(rn f t))(rn f z))) by
    (eapply ArithmeticFactTransport.transport;[|exact edge];fields).
   pose proof (ArithmeticOccurrenceVariableAction.sweep J (rs f fp)(rn f n) y (rn f b)(lam (rn f A)(rn f t))(rn f z) mm vv) as no.
   apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct J TLam TVar);[discriminate|eapply and_left;exact no].
 - intros nn raw deco;cbn [rename_formula];unfold num;rewrite ArithmeticCheckerFacts.fact_rename;apply and_intro;[exact nn|apply and_intro;assumption].
Defined.
Definition no_self G Y n D name t A B box k (M:derives G (conditions Y))(mx:derives G (cm box))(nf:derives G (num box name k))
 (operator:derives G (typed Y n D (var name)(pi A B)))(operand:derives G (typed Y n D t A)):
 ArithmeticFusedSymbolicCopyGrade.avoids G box k t.
Proof.
 intros J f c mv raw num0.
 pose proof (mv _ (and_left _ _ _ mx)) as mm;rewrite ArithmeticCheckerFacts.model_rename in mm.
 pose proof (mv _ nf) as nn;unfold num in nn;rewrite ArithmeticCheckerFacts.fact_rename in nn.
 pose proof (ArithmeticNaturalModelRecovery.cross_injective J (rn f(box 0))(rn f(box 1))(rn f(box 0))(rn f(box 1))
 (rn f name) c (rn f k) mm mm nn num0) as cn.
 assert (same:derives J (Eq (var (rn f name))(rn f t))).
 { eapply transitivity;[|exact raw];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact cn]. }
 pose proof (mv _ M) as m;rewrite conditions_rename in m.
 pose proof (mv _ operator) as oo;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in oo.
 pose proof (mv _ operand) as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in op.
 assert (other:derives J (typed (rename_parameters f Y)(rn f n)(rn f D)(var (rn f name))(rn f A))).
 { eapply ArithmeticFactTransport.transport;[|exact op];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact same]. }
 pose (Y':=rename_parameters f Y).
 pose (e:=ArithmeticTypingFunctionality.type_unique J (normal_bound Y')(syntax_bound Y')(syntax_table Y')(normal_table Y')(rn f n)(rn f D)(var(rn f name))(pi (rn f A)(rn f B))(rn f A)
 (original_model J Y' m)(normal_model J Y' m) oo other).
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply ArithmeticOrderDeductions.right_equality;[exact e|apply ArithmeticBinaryConstructors.first_bound].
Qed.
Definition first G X a p s r box fp n old k E c t F body U V l h z flag (original:nat->term) repl mark
 (M:derives G (ready X))(cm0:derives G (cm box))(lm:derives G (sm fp))
 (origin:derives G (ArithmeticLambdaCallOrigin.origin X a body U V l h z flag))
 (prefix:derives G (ArithmeticTypedOffsetPrefix.state (prefixes X)(Succ(a 0))(ArithmeticFreshProductGrades.ctx a) k E))
 (application:derives G (orig X (Add (Succ(a 0)) k) E (var c) t F original))
 (copied:derives G (move box k repl mark (app (var c) t)(stamp (original 5)(original 10)(original 12))
 (app (s 2)(s 3))(stamp (s 10)(s 4)(s 5))))
 (advanced:derives G (swept fp n (s 2)(s 4)(lam (r 2)(r 3))(r 4)))
 (dm:derives G (ArithmeticRankedRedexCases.model_at (pars p)))
 (rhs:ArithmeticRankedRedexCases.right G (ArithmeticRankedRedexProgram.Application old)(pars p) s):
 derives G (And (Eq (s 7)(a 7))(And (Eq (s 10)(a 9))(And (Eq (s 2) repl)(Eq (s 4) mark)))).
Proof.
 pose proof (ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cm0 copied) as rr.
 pose (head:=numeral G box k c (original 10) repl mark (s 2)(s 4) fp n (r 2)(r 3)(r 4) cm0 lm (and_left _ _ _ (and_right _ _ _ rr)) advanced).
 pose (syntax:=and_left _ _ _ application).
 pose (depth:=Add (Succ(a 0)) k).
 assert (ty:derives G (typed (obs X) depth E (var c)(pi (original 0)(original 1)))) by get syntax.
 assert (arg:derives G (typed (obs X) depth E t (original 0))) by get syntax.
 pose (model:=and_left _ _ _ M).
 pose (selected:=ArithmeticFusedSymbolicSelectedAlignment.source_number G (obs X) depth E c (pi (original 0)(original 1)) box k model ty cm0 (and_left _ _ _ head)).
 pose (oldgrades:=ArithmeticLambdaCallOrigin.at_call G X a body U V l h z flag k E c (original 0)(original 1)(original 2)(original 3)(original 4)(original 5) M origin prefix ty selected ltac:(get syntax)).
 pose (avoid:=no_self G (obs X) depth E c t (original 0)(original 1) box k model cm0 (and_left _ _ _ head) ty arg).
 pose (mark0:=and_right _ _ _ (and_right _ _ _ application)).
 assert (oldrhs:derives G (ent (src X) Zero depth t (original 12)(original 3)(original 13))) by (eapply and_left;eapply and_right;eapply and_left;do 3 eapply and_right;exact mark0).
 assert (source_model:derives G (ArithmeticRankedRedexCases.model_at (src X))) by (unfold src,ArithmeticRankedRedexCases.model_at;get M).
 pose (same:=ArithmeticFusedSymbolicCopyGrade.keep G (src X)(pars p)(s 0)(s 1)(s 3)(s 5)(s 7)(s 8) Zero depth t (original 12)(original 3)(original 13) box k repl mark source_model oldrhs dm rhs cm0 (and_right _ _ _ (and_right _ _ _ rr)) avoid).
 apply and_intro;[eapply transitivity;[apply symmetry;exact same|eapply and_left;exact oldgrades]|apply and_intro;[eapply transitivity;[apply symmetry;eapply and_left;exact rr|eapply and_right;exact oldgrades]|eapply and_right;exact head]].
Qed.
End ArithmeticFusedSymbolicApplicationGrade.
Print Assumptions ArithmeticFusedSymbolicApplicationGrade.first.
