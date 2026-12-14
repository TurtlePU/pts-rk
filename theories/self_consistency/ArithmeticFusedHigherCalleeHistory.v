(** Read the developed callee from its actual greedy prefix, with the
    independent physical radius.  The source argument bound is the
    usual guard of the greedy observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedModelSyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticSourceSubstitutionDestination ArithmeticGreedyBoundedEndpoint
 ArithmeticProjectedRawInput ArithmeticNeutralTraceReadback ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation ArithmeticTermTowerBounds
 ArithmeticConstructedStandardReadbackSyntax ArithmeticFusedZeroSelection ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTypedSourceApplicationReadback ArithmeticGuardedHeadStorePath ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicResidualProduct
 ArithmeticFusedHigherCalleeRead ArithmeticCapturedBinderRead ArithmeticCapturedBetaEndpoint ArithmeticReadbackWitness ArithmeticCapturedLowerEntry ArithmeticTypedSourceProductTyping ArithmeticBetaProductTyping
 ArithmeticNeutralClassifierReadback ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticSubstitutionCrossModel ArithmeticArgumentPruning.
Module ArithmeticFusedHigherCalleeHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation budget:=ArithmeticNeutralTraceReadback.budget.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound. Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation pi:=(binary TPi).
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Ltac lift m a law:=let h:=fresh in pose proof (m _ a) as h;rewrite law in h;exact h.
Definition observed G Q q n t z l Z (mq:derives G (conditions Q))(mp:derives G (fr q))(norm:derives G (nf Q n z))
 (scope:sc G n t)(size:derives G (Le t(q 0)))(trace:derives G (pre (q 0)(q 5)n t z l))
 (go:forall J f Y d,mv G J f->derives J (conditions Y)->derives J (read Y (rn f n)(rn f t)d(rn f z))->derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (v:=Add n t);pose (B:=budget q n z l v).
 pose (pkg:=ArithmeticNeutralTraceReadback.read G q v n t z l Q mp mq norm scope
   ltac:(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTermTowerBounds.increasing])
   ltac:(eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticTermTowerBounds.increasing])size trace).
 eapply (ArithmeticSourceModelWitnesses.with_model G (Add(sx B)(nx B)));intros J f R N T A m _ _ _ _ models.
 pose (Y:=ArithmeticTypedModelSyntax.instance (rn f(Add(sx B)(nx B)))R N T A).
 pose proof (m _ pkg) as transferred;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename in transferred.
 change (derives J (ArithmeticConstructedStandardReadbackSyntax.package (rn f B)(rn f n)(rn f t)(rn f z))) in transferred.
 assert (cs:derives J (Le(sx(rn f B))(syntax_bound Y))).
 { eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];pose proof (m _ (ArithmeticAdditionCancellation.extend_right G (sx B)(nx B))) as p;cbn [rename_formula] in p;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in p;exact p. }
 assert (cn:derives J (Le(nx(rn f B))(normal_bound Y))).
 { eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];pose proof (m _ (ArithmeticDigitBounds.extend_left G (sx B)(nx B))) as p;cbn [rename_formula] in p;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in p;exact p. }
 pose (chosen:=ArithmeticSourceSubstitutionDestination.transfer _ _ _ _ _ _ models cs cn transferred).
 eapply ex_elim;[exact chosen|]. match goal with |-derives (?F::?D) _=>pose (m1:=ArithmeticSourceModelWitnesses.under_binder J F);pose proof (and_right _ _ _ (here D F)) as r0;pose (K:=F::D) end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 change (derives K (read (rename_parameters S Y)(rn S(rn f n))(rn S(rn f t))(Var 0)(rn S(rn f z)))) in r0;rewrite !rename_term_comp in r0.
 exact (go _ _ (rename_parameters S Y)(Var 0)(ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1)ltac:(lift m1 models conditions_rename)r0).
Qed.
Theorem at_head G Q q n B v old new A C depth z l Z
 (mq:derives G (conditions Q))(mp:derives G (fr q))(norm:derives G (nf Q n z))
 (advance:adv G n B v old new)(site:exposed G n old new A C depth)
 (size:derives G (Le new(q 0)))(trace:derives G (pre (q 0)(q 5)n new z l))
 (go:forall J f Y d k da db a b,mv G J f->derives J (conditions Y)->
  derives J (Le(Add(rn f(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site))k)d)->
  derives J (Eq k (ArithmeticCapturedBinderRead.script false da db))->derives J (Eq (rn f z)(pi a b))->
  derives J (read Y (rn f n)(rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))da a)->
  derives J (read Y (Succ(rn f n))(rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))db b)->
  derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (scope:=ArithmeticFusedSymbolicClassifierAdvance.after_scope _ _ _ _ _ _ advance).
 destruct site as [W N P S R T H E models a b i j k cost first dom cod left right count carried joint oa ob].
 destruct carried as [V F X D Sb Tb Pb Hb mr ms mn mh len dev head].
 eapply (observed G Q q n new z l Z mq mp norm scope size trace).
 intros J f Y d m my rd;pose proof (m _ head) as h0;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in h0.
 eapply (ArithmeticFusedHigherCalleeRead.components J Y (rn f V)(rn f F)(rn f Sb)(rn f Tb)(rn f Pb)(rn f Hb)(rn f n)(rn f new)(rn f count)
  (rn f left)(rn f right)d(rn f z) _ my ltac:(lift m mr model_rename)ltac:(lift m mn ArithmeticNormalizedFacts.model_rename)
  ltac:(lift m mh ArithmeticHeadPathProgram.model_rename)h0 rd).
 intros K g Q0 e ds dc a0 b0 m1 mq0 inc pay script shape s0 s1;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in pay;repeat rewrite rename_term_comp in shape;repeat rewrite rename_term_comp in s0;repeat rewrite rename_term_comp in s1;exact (go K (fun i=>g(f i)) Q0 (rn g d)e ds dc a0 b0 (ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1)mq0 pay script shape s0 s1).
Qed.
Definition observed_components Y n D C L R a b da db ag av bg bv:=And (read Y n L da a)
 (And (read Y (Succ n)R db b)(ArithmeticTypedSourceProductTyping.components Y n D a b C ag av bg bv)).
Theorem at_row G Q (s:nat->term)body x h y j old new A B depth Z (mq:derives G (conditions Q))
 (row:derives G (ArithmeticCapturedLowerEntry.row Q s body x h y j))
 (advance:adv G (s 0)(s 4)(s 2)old new)(site:exposed G (s 0)old new A B depth)
 (go:forall J f Y k da db a b ag av bg bv,mv G J f->derives J (conditions Y)->
  derives J (Le(Add(rn f (ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site)) k)(rn f j))->
  derives J (Eq k (ArithmeticCapturedBinderRead.script false da db))->derives J (Eq(rn f(s 6))(pi a b))->
  derives J (observed_components Y (rn f(s 0))(rn f(s 1))(rn f(s 10))
    (rn f(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))
    (rn f(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))a b da db ag av bg bv)->derives J (rename_formula f Z)):derives G Z.
Proof.
 assert (r:derives G (ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)(s 0)(s 2)(s 4)(s 6)y j)) by (do 9 eapply and_right;exact row).
 destruct advance as [W R mr call V F S0 m1 m2 step scope0 scope1].
 pose (e:=ArithmeticSubstitutionCrossModel.unique G (syntax_bound Q)(syntax_table Q) W R Zero (s 2)(s 4)y new
   (original_model _ _ mq) mr (and_left _ _ _ r)call).
 assert (rd:derives G (read Q (s 0)new j(s 6))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ r)];repeat first [split|apply eq_reflexivity|exact tt|exact e]. }
 pose (target:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ row))))).
 assert (num:derives G (fact (syntax_table Q)(Succ(syntax_bound Q)) Natural [s 9;s 10])) by (eapply and_left;do 7 eapply and_right;exact row).
 eapply (ArithmeticFusedHigherCalleeRead.at_head _ _ _ _ _ _ _ _ _ _ Z mq site rd).
 intros J f Y k da db a b m my incl cost script shape ra rb.
 pose proof (m _ (and_left _ _ _ target)) as ty;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ty.
 pose proof (m _ (and_right _ _ _ target)) as form;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in form.
 pose proof (m _ num) as num0;rewrite fact_rename in num0.
 pose (sort:=unary TSort (rn f(s 9))).
 assert (typed:derives J (ArithmeticTypedEnvironmentSyntax.typing Y (rn f(s 0))(rn f(s 1))(pi a b)sort)).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ _ _ incl ty)];repeat first [split|apply eq_reflexivity|exact tt|exact shape]. }
 assert (normal:derives J (nf Y (rn f(s 0))(pi a b))).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal [rn f(s 0);rn f(s 6)] incl form)];repeat first [split|apply eq_reflexivity|exact tt|exact shape]. }
 eapply (ArithmeticBetaProductTyping.at_sort J Y (rn f(s 0))(rn f(s 1))a b sort (rn f(s 9))(rn f(s 10)) _ my normal typed (eq_reflexivity _ _)
    (ArithmeticTypedSourceTransfer.numeric _ _ _ _ _ incl num0)).
 intros D g ag av bg bv mv1 components;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mv1 _ cost) as pay;cbn [rename_formula rename_term] in pay;rewrite !rename_term_comp in pay.
 pose proof (mv1 _ shape) as shape1;cbn [rename_formula] in shape1;rewrite rename_term_comp,binary_rename in shape1.
 pose proof (mv1 _ script) as scr;cbn [rename_formula] in scr;unfold ArithmeticCapturedBinderRead.script,ArithmeticCapturedBinderRead.inner in scr;
   rewrite ArithmeticArgumentPruning.unary_rename,binary_rename in scr.
 eapply (go D (fun i=>g(f i))(rename_parameters g Y)(rn g k)(rn g da)(rn g db)(rn g a)(rn g b)ag av bg bv
   (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv1)ltac:(lift mv1 my conditions_rename)pay scr shape1).
 unfold observed_components;apply and_intro;[|apply and_intro].
 - pose proof (mv1 _ ra) as read0;rewrite ArithmeticTypedSourcePackets.read_rename,!rename_term_comp in read0;exact read0.
 - pose proof (mv1 _ rb) as read0;rewrite ArithmeticTypedSourcePackets.read_rename in read0;cbn [rename_term] in read0;rewrite !rename_term_comp in read0;exact read0.
 - repeat rewrite rename_term_comp in components;exact components.
Qed.
End ArithmeticFusedHigherCalleeHistory.
Print Assumptions ArithmeticFusedHigherCalleeHistory.at_head.
Print Assumptions ArithmeticFusedHigherCalleeHistory.at_row.
