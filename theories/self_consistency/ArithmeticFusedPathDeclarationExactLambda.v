(** Choose one actual lambda mark together with its typed chart and
    its exact two component prices, before the mark is used for the
    physical substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticTypingShiftSetup ArithmeticRankedRedexProgram ArithmeticRankedLookupInterfaces ArithmeticOriginalLambdaArgument
 ArithmeticLambdaGradeDecoration ArithmeticLambdaCallOrigin ArithmeticLambdaClassifierComponents ArithmeticTypedSourceProductTyping ArithmeticMaximumFunctionality ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkRules ArithmeticFusedSelectedTypedMarkTyping ArithmeticFusedSelectedTypedMarkJoin
 ArithmeticFusedSelectedTypedMarkSynthesis ArithmeticFusedSelectedTypedMarkInduction ArithmeticFusedOccurrenceCopyInterface ArithmeticSelectedLambdaComparison
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticDomainSyntax
 ArithmeticProjectedBinderWeakening ArithmeticSourceBinderOffsets ArithmeticFusedPathDeclarationLambdaSeed ArithmeticFactTransport.
Module ArithmeticFusedPathDeclarationExactLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation args:=ArithmeticOriginalLambdaArgument.args. Local Abbreviation input0:=ArithmeticLambdaCallOrigin.input. Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation ranks0:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation actual:=ArithmeticSourceBinderOffsets.input. Local Abbreviation marked:=ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation table:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed. Local Abbreviation output:=ArithmeticFusedSelectedTypedMarkWitness.output.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation source:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation frame S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)).
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let e:=constr:(and_right _ _ _ h)in field e].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition top G X S Z n D t a (mx:derives G(ready X))(fr:derives G(frame S X))(chart:derives G(table X Z))
 (nf:derives G(normal(obs X)n t))(ty:derives G(typ(obs X)n D t(srt a))):derives G(output X Z n D t(srt a)Zero).
Proof.
 pose(rows:=ArithmeticFusedSelectedTypedMarkSynthesis.rows _ _ _ _ chart mx fr).
 eapply(ArithmeticFusedSelectedTypedMarkTyping.top _ X Z(Succ t));[|apply reflexive|exact nf|exact ty].
 unfold ArithmeticFusedSelectedTypedMarkInduction.prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under;exact(ArithmeticDomainDeductions.fresh_all G _ rows).
Qed.
Definition join G X S Z n D A t B g gv a i b j l h r z (mx:derives G(ready X))(fr:derives G(frame S X))(chart:derives G(table X Z))
 (total:derives G(input0 X(args n D A B g gv a i b j)t))(left:derives G(signed X Z n D A(srt a)Zero l h))
 (right:derives G(signed X Z(Succ n)(xt D A)t B j r z)):
 derives G(And(signed X Z n D(lam A t)(pi A B)gv(bind gv i l r)(Succ Zero))(read0(source X)n(lam A t)(bind gv i l r)i j)).
Proof.
 pose(ty:=and_left _ _ _ total). pose(info:=and_right _ _ _ (and_right _ _ _ ty)). pose(comp:=and_left _ _ _ info).
 pose(tag:=ArithmeticLambdaGradeDecoration.label G X S n D A t B g gv a i b j l h r z mx fr ty(and_left _ _ _ left)(and_left _ _ _ right)).
 pose(root:=and_left _ _ _ tag). apply and_intro;[apply and_intro;[exact root|]|exact(ArithmeticFusedOccurrenceCopyInterface.original _ _ _ _ _ _ _ _ _ _ _ _ _ tag)].
 eapply(ArithmeticFusedSelectedTypedMarkRules.binder G X Z true n D A t(pi A B)B a i gv l r(Succ Zero)b j z);[exact chart|exact(and_left _ _ _ (and_right _ _ _ ty))|apply and_intro;field comp|
 exact(and_left _ _ _ (and_right _ _ _ info))|exact(and_right _ _ _ left)|exact(and_right _ _ _ right)|exact root|
 apply and_intro;[apply eq_reflexivity|apply and_intro;[apply and_intro;field comp|exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ right))))]]].
Qed.
Definition choose G X S Z n D A t B g gv a i b j R (mx:derives G(ready X))(fr:derives G(frame S X))(chart:derives G(table X Z))
 (total:derives G(input0 X(args n D A B g gv a i b j)t))
 (use:forall K f mark,mv G K f->derives K(signed(ren f X)(rn f Z)(rn f n)(rn f D)(lam(rn f A)(rn f t))(pi(rn f A)(rn f B))(rn f gv)mark(Succ Zero))->
 derives K(read0(source(ren f X))(rn f n)(lam(rn f A)(rn f t))mark(rn f i)(rn f j))->derives K(rename_formula f R)):derives G R.
Proof.
 pose(tt:=and_left _ _ _ total). pose(info:=and_right _ _ _ (and_right _ _ _ tt)). pose(comp:=and_left _ _ _ info).
 assert(ann:derives G(output X Z n D A(srt a)Zero))by(eapply top;[exact mx|exact fr|exact chart|field comp|field comp]).
 assert(body:derives G(output X Z(Succ n)(xt D A)t B j))by(eapply(ArithmeticFusedSelectedTypedMarkSynthesis.synthesize G X S Z(Succ n)(xt D A)t B b j chart mx fr);
 [exact(and_right _ _ _ (and_right _ _ _ info))|exact(and_left _ _ _ (and_right _ _ _ info))|apply and_intro;field comp]).
 eapply(ArithmeticFusedSelectedTypedMarkJoin.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ ann body);intros K f l h r z m left right.
 rewrite ArithmeticArgumentPruning.unary_rename in left;rewrite ArithmeticBinaryConstructors.binary_rename in right.
 pose proof(m _ total)as input;rewrite ArithmeticLambdaCallOrigin.input_ren in input.
 pose(w:=join K(ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S)(rn f Z)(rn f n)(rn f D)(rn f A)(rn f t)(rn f B)(rn f g)(rn f gv)(rn f a)(rn f i)(rn f b)(rn f j)l h r z
 ltac:(take m mx ArithmeticSelectedStampLeaves.ready_ren)ltac:(take m fr ArithmeticSelectedDeclarationHead.inputs_ren)ltac:(take m chart ArithmeticFusedSelectedTypedMarkTable.model_ren)input left right).
 exact(use K f(bind(rn f gv)(rn f i)l r)m(and_left _ _ _ w)(and_right _ _ _ w)).
Qed.
Definition signed_term G X Z n D t u T U g l h (e:derives G(Eq t u))(c:derives G(Eq T U))(s:derives G(signed X Z n D t T g l h)):
 derives G(signed X Z n D u U g l h).
Proof.
 pose proof(eq_subst G t u(signed(ren S X)(shift_term Z)(shift_term n)(shift_term D)(Var 0)(shift_term U)(shift_term g)(shift_term l)(shift_term h))e)as t0.
 pose proof(eq_subst G T U(signed(ren S X)(shift_term Z)(shift_term n)(shift_term D)(shift_term t)(Var 0)(shift_term g)(shift_term l)(shift_term h))c)as ty0.
 unfold inst in t0,ty0;rewrite !ArithmeticFusedSelectedTypedMarkWitness.signed_sub,!sub_shift in t0,ty0;cbn[subst_term replace_zero]in t0,ty0;
 rewrite !instantiate_shift_term in t0,ty0;exact(t0(ty0 s)).
Qed.
Definition read_term G p n t u l i j (e:derives G(Eq t u))(rd:derives G(read0 p n t l i j)):derives G(read0 p n u l i j).
Proof.
 pose proof(eq_subst G t u(read0(fun z=>shift_term(p z))(shift_term n)(Var 0)(shift_term l)(shift_term i)(shift_term j))e)as z.
 unfold inst in z;rewrite !ArithmeticFusedOccurrenceCopyInterface.reading_sub in z;cbn[subst_term replace_zero]in z;rewrite !instantiate_shift_term in z.
 match type of z with (derives G(read0 ?pp _ _ _ _ _)->derives G(read0 ?qq _ _ _ _ _))=>rewrite (ArithmeticFusedOccurrenceCopyInterface.reading_ext pp p n t l i j (fun k=>instantiate_shift_term t(p k))),(ArithmeticFusedOccurrenceCopyInterface.reading_ext qq p n u l i j (fun k=>instantiate_shift_term u(p k))) in z end.
 exact(z rd).
Qed.
Definition offer G X Z n D u V A gv result:=forall J f B a i b j mark,mv G J f->derives J(Eq(rn f V)(pi(rn f A)B))->
 derives J(ranks0(obs(ren f X))(rn f n)(rn f D)(rn f A)B a i b j)->derives J(view(Succ i)j(rn f gv))->
 derives J(signed(ren f X)(rn f Z)(rn f n)(rn f D)(rn f u)(rn f V)(rn f gv)mark(Succ Zero))->
 derives J(read0(source(ren f X))(rn f n)(rn f u)mark i j)->derives J(rename_formula f result).
Definition lift G X Z n D u V A gv result J f (m:mv G J f)(go:offer G X Z n D u V A gv result):
 offer J(ren f X)(rn f Z)(rn f n)(rn f D)(rn f u)(rn f V)(rn f A)(rn f gv)(rename_formula f result).
Proof.
 intros K k B a i b j mark more shape ranks0 total row reading;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ren_comp in ranks0,row,reading;repeat rewrite rename_term_comp in shape;repeat rewrite rename_term_comp in ranks0;repeat rewrite rename_term_comp in total;repeat rewrite rename_term_comp in row;repeat rewrite rename_term_comp in reading.
 exact(go K(fun z=>k(f z))B a i b j mark(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)shape ranks0 total row reading).
Qed.
Definition at_price G X S Z n D u V A t B g gv a i b j result (mx:derives G(ready X))(fr:derives G(frame S X))(chart:derives G(table X Z))
 (data:derives G(actual(obs X)n D u V g gv))(lambda:derives G(Eq u(lam A t)))(product:derives G(Eq V(pi A B)))
 (pairs:derives G(ranks0(obs X)n D A B a i b j))(go:offer G X Z n D u V A gv result):derives G result.
Proof.
 pose(fn:=and_left _ _ _ data). pose(type0:=and_left _ _ _ (and_right _ _ _ data)). pose(value:=and_right _ _ _ (and_right _ _ _ data)).
 assert(inputs:derives G(actual(obs X)n D(lam A t)(pi A B)g gv)).
 {apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|exact value]];eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ fn)| |exact(and_right _ _ _ fn)| |exact(and_left _ _ _ type0)| |exact(and_right _ _ _ type0)];eqs. }
 pose(seed:=ArithmeticFusedPathDeclarationLambdaSeed.at_components _ _ _ _ _ _ _ _ _ _ _ _ _ mx inputs pairs).
 eapply(choose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mx fr chart(and_left _ _ _ seed));intros J f mark m signed0 read.
 pose proof(m _ lambda)as eqt;cbn[rename_formula]in eqt;rewrite ArithmeticBinaryConstructors.binary_rename in eqt.
 pose proof(m _ product)as eqb;cbn[rename_formula]in eqb;rewrite ArithmeticBinaryConstructors.binary_rename in eqb.
 eapply(go J f(rn f B)(rn f a)(rn f i)(rn f b)(rn f j)mark m);[exact eqb|take m pairs ArithmeticRankedLookupInterfaces.grades_ren|
 take m (and_right _ _ _ seed) ArithmeticMaximumFunctionality.view_rename|
 exact(signed_term _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ eqt)(symmetry _ _ _ eqb)signed0)|exact(read_term _ _ _ _ _ _ _ _ (symmetry _ _ _ eqt)read)].
Qed.
Definition at_product G X S Z n D u V A t B g gv result (mx:derives G(ready X))(fr:derives G(frame S X))(chart:derives G(table X Z))
 (data:derives G(actual(obs X)n D u V g gv))(lambda:derives G(Eq u(lam A t)))(product:derives G(Eq V(pi A B)))(go:offer G X Z n D u V A gv result):derives G result.
Proof.
 pose(fn:=and_left _ _ _ data). pose(t0:=and_left _ _ _ (and_right _ _ _ data)). pose(no:=and_right _ _ _ (and_right _ _ _ data)).
 assert(nf:derives G(normal(obs X)n(lam A t)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ fn)];eqs).
 assert(ty:derives G(typ(obs X)n D(lam A t)V))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ fn)];eqs).
 eapply(ArithmeticLambdaClassifierComponents.at_product _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ mx)nf ty(and_right _ _ _ t0)(and_left _ _ _ t0)no product).
 intros J f a i b j m formed. pose(cc:=and_left _ _ _ formed).
 pose proof(m _ product)as pb;cbn[rename_formula]in pb;rewrite ArithmeticBinaryConstructors.binary_rename in pb.
 pose proof(m _ lambda)as lm;cbn[rename_formula]in lm;rewrite ArithmeticBinaryConstructors.binary_rename in lm.
 eapply(at_price J(ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S)(rn f Z)(rn f n)(rn f D)(rn f u)(rn f V)(rn f A)(rn f t)(rn f B)(rn f g)(rn f gv)a i b j);
 first[exact pb|exact lm|take m mx ArithmeticSelectedStampLeaves.ready_ren|take m fr ArithmeticSelectedDeclarationHead.inputs_ren|take m chart ArithmeticFusedSelectedTypedMarkTable.model_ren|
 take m data ArithmeticSourceBinderOffsets.input_ren|apply and_intro;apply and_intro;field cc|exact(lift _ _ _ _ _ _ _ _ _ _ _ _ m go)].
Qed.
Theorem at_lambda G X S Z n D u V A t g gv result (mx:derives G(ready X))(fr:derives G(frame S X))(chart:derives G(table X Z))
 (data:derives G(actual(obs X)n D u V g gv))(lambda:derives G(Eq u(lam A t)))(go:offer G X Z n D u V A gv result):derives G result.
Proof.
 pose(fn:=and_left _ _ _ data).
 assert(nf:derives G(normal(obs X)n(lam A t)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ fn)];eqs).
 assert(ty:derives G(typ(obs X)n D(lam A t)V))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ fn)];eqs).
 eapply(ArithmeticLambdaClassifierComponents.choose _ _ _ _ _ _ _ _ (and_left _ _ _ mx)nf ty);intros J f B m product.
 pose proof(m _ lambda)as lm;cbn[rename_formula]in lm;rewrite ArithmeticBinaryConstructors.binary_rename in lm.
 eapply(at_product J(ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S)(rn f Z)(rn f n)(rn f D)(rn f u)(rn f V)(rn f A)(rn f t)B(rn f g)(rn f gv));
 first[exact product|exact lm|take m mx ArithmeticSelectedStampLeaves.ready_ren|take m fr ArithmeticSelectedDeclarationHead.inputs_ren|take m chart ArithmeticFusedSelectedTypedMarkTable.model_ren|
 take m data ArithmeticSourceBinderOffsets.input_ren|exact(lift _ _ _ _ _ _ _ _ _ _ _ _ m go)].
Qed.
End ArithmeticFusedPathDeclarationExactLambda.
Print Assumptions ArithmeticFusedPathDeclarationExactLambda.at_lambda.
