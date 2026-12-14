(** Source sort and product keep rigid raw heads. A raw variable with a possible contraction must be the selected variable. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeView
 ArithmeticCapturedBinderRead ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticPairDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedHeadCases ArithmeticRankedSubstitutionVariable ArithmeticCopiedLambdaOrigin ArithmeticOperationLeaves ArithmeticTreeDeductions ArithmeticNeutralTraceSteps.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticTreeCodes ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticNeutralSpineInduction ArithmeticNeutralSpineGrade ArithmeticNormalizedInversion ArithmeticRelativeHornCases ArithmeticNormalizedFacts ArithmeticParallelPassBounds.
Module ArithmeticNeutralSpineLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation app:=(binary TApp).
Local Abbreviation sub Q k a b x:=(fact (syntax_table Q)(Succ(syntax_bound Q)) Substitute [k;a;b;x]).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation is_lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation sat:=ArithmeticCopiedLambdaOrigin.selected.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation input:=ArithmeticNeutralSpineInduction.input.
Local Abbreviation priced:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation weak P n t w u:=(ArithmeticNormalizedFacts.fact (normal_table P)(Succ(normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;t;w;u]).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Definition basis G P Q p:=forall J f name T,move G J f->derives J (raw (rename_parameters f P) Natural [name;rn f(p 2)])->
 derives J (ty (rename_parameters f P)(rn f(p 0))(rn f(p 1))(var name) T)->
 derives J (priced (rename_parameters f Q)(rn f(p 4))(rn f(p 0))(rn f(p 1)) T).
Definition rigid G P p t T x w y tag v (L:ArithmeticTreeCodes.tag_number TLam<>ArithmeticTreeCodes.tag_number tag)(W:ArithmeticNormalizedInversion.weak_cases tag=[])
 (M:derives G (conditions P))(E:derives G (Eq x(unary tag v)))(H:derives G (input P p t T x w y)):derives G Bot.
Proof.
 eapply or_elim;[get H| |].
 - eapply (ArithmeticTreeDeductions.unary_distinct _ TLam tag);[exact L|eapply transitivity;[apply symmetry;apply here|apply under;exact E]].
 - assert (wf:derives (weak P (p 5) x w y::G) (weak P (p 5)(unary tag v) w y)) by (eapply ArithmeticFactTransport.transport;[|apply here];split;[apply eq_reflexivity|split;[apply under;exact E|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]).
   pose proof (ArithmeticNormalizedInversion.weak_invert _ tag _ _ _ _ _ _ _ _ _ (under _ _ _ (normal_model _ _ M)) wf) as impossible;rewrite W in impossible;exact impossible.
Qed.
Definition leaf G P Q p t T x w y isvar c (M:derives G (conditions P))(B:basis G P Q p)(H:derives G (input P p t T x w y))
 (E:derives G (Eq t(unary (ArithmeticScopeConstructors.leaf_tag isvar) c))):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof.
 assert (sx:derives G (sub P (p 2)(p 3) t x)) by get H.
 assert (sv:derives G (sub P (p 2)(p 3)(unary (ArithmeticScopeConstructors.leaf_tag isvar) c) x)) by (eapply ArithmeticFactTransport.transport;[|exact sx];eqs).
 destruct isvar.
 - eapply (ArithmeticRankedSubstitutionVariable.view G (syntax_bound P)(syntax_table P)(p 2)(p 3) c x _ (original_model _ _ M) sv).
   + intros J f name m v;apply false_elim;pose proof (m _ M) as mm;rewrite conditions_rename in mm;pose proof (m _ H) as h;rewrite ArithmeticNeutralSpineInduction.inp_ren in h.
     eapply (rigid J (rename_parameters f P)(act f p)(rn f t)(rn f T)(rn f x)(rn f w)(rn f y) TVar name);[discriminate|reflexivity|exact mm|exact v|exact h].
   + intros J f m num selected;rewrite ArithmeticNeutralSpineGrade.priced_ren;pose proof (m _ (and_left _ _ _ H)) as tv;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in tv.
     pose proof (m _ E) as shape;change (derives J (Eq (rn f t)(rn f(var c)))) in shape;rewrite ArithmeticArgumentPruning.unary_rename in shape.
     eapply (B J f (rn f c)(rn f T) m num);eapply ArithmeticFactTransport.transport;[|exact tv];eqs.
 - apply false_elim;eapply (rigid G P p t T x w y TSort c);[discriminate|reflexivity|exact M| |exact H].
   exact (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ M) sv).
Qed.
Definition product G P Q p t T x w y C V (M:derives G (conditions P))(H:derives G (input P p t T x w y))
 (E:derives G (Eq t(binary TPi C V))):derives G (priced Q (p 4)(p 0)(p 1) T).
Proof.
 assert (sx:derives G (sub P (p 2)(p 3) t x)) by get H.
 assert (sp:derives G (sub P (p 2)(p 3)(binary TPi C V) x)) by (eapply ArithmeticFactTransport.transport;[|exact sx];eqs).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.PiNode _ _ _ _ C V x (original_model _ _ M) sp)];unfold ArithmeticQuantifierBlocks.raise;apply false_elim.
 match goal with |-derives (?A::?K) _=>pose (g:=fun i=>3+i);pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G (syntax_bound P) A);pose proof (and_left _ _ _ (here K A)) as e end.
 pose proof (m _ H) as h;rewrite ArithmeticNeutralSpineInduction.inp_ren in h;pose proof (m _ M) as mm;rewrite conditions_rename in mm.
 eapply (rigid _ (rename_parameters g P)(act g p)(rn g t)(rn g T)(rn g x)(rn g w)(rn g y) TPi (ArithmeticTreeCodes.pair_term (Var 2)(Var 1)));[discriminate|reflexivity|exact mm|exact e|exact h].
Qed.
End ArithmeticNeutralSpineLeaves.
Print Assumptions ArithmeticNeutralSpineLeaves.leaf.
Print Assumptions ArithmeticNeutralSpineLeaves.product.
