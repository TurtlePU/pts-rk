(** For a sorted original application, a normal non-lambda operand leaves
    the raw result normal. The two original Substitute clauses whose output
    can be a sort determine the hidden codomain exactly. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets ArithmeticTypedSourceLeafPackets ArithmeticNaturalInjectivity ArithmeticTypedSourceTransfer
 ArithmeticClauseArguments ArithmeticHornCases ArithmeticConstructorInversion ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTreeDeductions
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource ArithmeticAtomicContractumObserver
 ArithmeticDevelopedReadbackAgreement ArithmeticDevelopedNormalDigit ArithmeticFusedZeroApplication ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticFusedSpineImages ArithmeticTypedLiftFresh ArithmeticFactTransport ArithmeticCallCongruence ArithmeticTypingLeafValues.
Module ArithmeticFusedPathDeclarationSortOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module A:=ArithmeticFusedPathDeclarationApplicationSource.ArithmeticFusedPathDeclarationApplicationSource.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation sub Q u t y:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;u;t;y]). Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition choice t u g:=Or(Eq t(srt g))(And(Eq t(var(nc 0)))(Eq u(srt g))).
Lemma choice_ren t u g f:rename_formula f(choice t u g)=choice(rn f t)(rn f u)(rn f g).
Proof. unfold choice;cbn[rename_formula];rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition plan:ArithmeticArgumentPruning.plan Substitute 3 TSort(ArithmeticCheckerInversion.selected Substitute)[subst_sort;subst_selected].
Proof. unfold ArithmeticCheckerInversion.selected;ArithmeticConstructorInversion.build_plan. Defined.
Definition raw G Q t u g (mq:derives G(conditions Q))(op:derives G(sub Q u t(srt g))):derives G(choice t u g).
Proof.
 eapply ArithmeticHornCases.run;[|exact(ArithmeticArgumentPruning.checker G Substitute 3 TSort [subst_sort;subst_selected]plan _ _ _ [Zero;u;t;srt g]g eq_refl(original_model _ _ mq)op)].
 split;[|split;[|exact tt]];unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise;rewrite choice_ren.
 - apply or_left. pose(h:=ArithmeticClauseArguments.copy_branch subst_sort G(syntax_bound Q)(syntax_table Q)(Succ(syntax_bound Q))Substitute[Var 0;Var 1;srt(Var 2);srt(Var 2)][Zero;u;t;srt g]2 3 eq_refl eq_refl).
   unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise in h;cbn [nth rename_formula]in h;rewrite ArithmeticArgumentPruning.unary_rename in h;exact h.
 - pose(f:=fun i=>3+i). pose(P:=rename_parameters f Q).
   match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(syntax_bound Q)F);pose(actual:=here K F)end.
   pose(arg:=ArithmeticClauseArguments.argument J subst_selected (syntax_table Q)(Succ(syntax_bound Q))Substitute[Var 0;Var 1;var(Var 2);Var 1][Zero;u;t;srt g]).
   pose(cut:=arg 0 eq_refl actual). pose(operand:=arg 1 eq_refl actual). pose(src:=arg 2 eq_refl actual). pose proof(arg 3 eq_refl actual)as out;cbn[nth]in out;unfold ArithmeticClauseFormula.up in out;rewrite ArithmeticArgumentPruning.unary_rename in out.
   pose(nv:=ArithmeticClauseArguments.premise J subst_selected(syntax_table Q)(Succ(syntax_bound Q))(invoke Substitute[Zero;u;t;srt g])1 Natural[Var 2;Var 0]ltac:(cbn;lia)eq_refl actual).
   pose proof(m _ mq)as mr;rewrite conditions_rename in mr.
   assert(n0:derives J(fact(syntax_table P)(Succ(syntax_bound P))Natural[Var 2;Zero]))by(eapply ArithmeticFactTransport.transport;[|exact nv];repeat first[split|exact tt|apply eq_reflexivity|exact cut]).
   pose(tag:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ (original_model _ _ mr)n0(ArithmeticTypedSourceLeafPackets.zero_value _ _ mr)).
   apply or_right,and_intro;[eapply transitivity;[apply symmetry;exact src|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact tag]]|eapply transitivity;[apply symmetry;exact operand|exact out]].
Qed.
Definition normal_result G P N Q n k t u x h z (mp:derives G(conditions P))(mn:derives G(conditions N))(mq:derives G(conditions Q))
 (nt:derives G(nf P(Succ n)t))(nu:derives G(nf N n u))(neutral:derives G(Not(lambda u)))(cut:derives G(Le k n))(obs:derives G(row Q n k u t x h z)):
 derives G(Eq x z).
Proof.
 pose(atom:=ArithmeticFusedZeroApplication.normal_nonlambda _ _ _ _ mn nu neutral).
 eapply(ArithmeticDevelopedReadbackAgreement.together G P N Zero _ mp mn);intros J f K m mk ip inn _.
 pose(Q1:=rename_parameters f Q). pose proof(m _ mq)as qm;rewrite conditions_rename in qm. pose proof(m _ obs)as ops;rewrite ArithmeticCapturedBinderRows.row_ren in ops.
 eapply(ArithmeticAtomicContractumObserver.fresh J K(syntax_bound Q1)(syntax_table Q1)(rn f t)(rn f n)(rn f k)(rn f u)(rn f x)_ mk(original_model _ _ qm)(and_left _ _ _ ops));
 [eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ip|take m nt ArithmeticHereditaryNormalSyntax.normal_rename]|eapply ArithmeticTypedSourceTransfer.auxiliary;[exact inn|take m atom ArithmeticNormalizedFacts.fact_rename]|exact(m _ cut)|].
 intros L g M more mm normal. pose proof(more _ qm)as mq2;rewrite conditions_rename in mq2.
 exact(ArithmeticDevelopedNormalDigit.identity L M(rename_parameters g Q1)(rn g(rn f n))(rn g(rn f x))(rn g(rn f h))(rn g(rn f z))mm mq2 normal ltac:(take more (and_right _ _ _ ops) ArithmeticTypedSourcePackets.read_rename)).
Qed.
Definition at_endpoint G Q N j n D f u T g U B c cv d dv x h p (mq:derives G(conditions Q))(mn:derives G(conditions N))(nl:derives G(Not(lambda u)))
 (end0:derives G(Eq T(srt g)))(s:derives G(A.mixture Q N j n D f u T U B c cv d dv x h p)):derives G(choice B u g).
Proof.
 pose(sf:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ s))). pose(sa:=and_left _ _ _ (and_right _ _ _ s)). pose(na:=and_right _ _ _ (and_left _ _ _ sa)).
 assert(raw0:derives G(sub Q u B x))by exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ s))))))).
 assert(rr0:derives G(rd Q n x h T))by exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ s)))))))).
 assert(r:derives G(row Q n Zero u B x h(srt g)))by(apply and_intro;[exact raw0|eapply ArithmeticFactTransport.transport;[|exact rr0];eqs]).
 eapply(ArithmeticFusedPathDeclarationProductSource.normals G Q n D f U B _ mq sf);intros J l M m mm _ nb;rewrite choice_ren.
 pose proof(m _ r)as rr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in rr.
 pose proof(m _ mn)as mn1;rewrite conditions_rename in mn1. pose proof(m _ mq)as mq1;rewrite conditions_rename in mq1. pose proof(m _ nl)as nn;unfold Not in nn;cbn[rename_formula]in nn;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nn.
 pose(agree:=normal_result J M(rename_parameters l N)(rename_parameters l Q)(rn l n)Zero(rn l B)(rn l u)(rn l x)(rn l h)(srt(rn l g))mm mn1 mq1 nb ltac:(take m na ArithmeticHereditaryNormalSyntax.normal_rename)nn(zero _ _)rr).
 eapply raw;[exact mq1|eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rr)];eqs].
Qed.
Theorem neutral G Q N j n D f u g U B c cv d dv x h p (mq:derives G(conditions Q))(mn:derives G(conditions N))(nl:derives G(Not(lambda u)))
 (s:derives G(A.mixture Q N j n D f u(srt g)U B c cv d dv x h p)):derives G(choice B u g).
Proof. exact(at_endpoint G Q N j n D f u(srt g)g U B c cv d dv x h p mq mn nl(eq_reflexivity _ _)s). Qed.
Theorem variable G Q N j n D f u g U B c cv d dv x h p a (mq:derives G(conditions Q))(mn:derives G(conditions N))(shape:derives G(Eq u(var a)))
 (s:derives G(A.mixture Q N j n D f u(srt g)U B c cv d dv x h p)):derives G(Eq B(srt g)).
Proof.
 pose(rigid:=ArithmeticFusedSpineImages.transfer G(var a)u(symmetry _ _ _ shape)(ArithmeticTypedLiftFresh.variable_not_lambda _ _)).
 eapply or_elim;[exact(neutral _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq mn rigid s)|apply here|apply false_elim].
 eapply(ArithmeticTreeDeductions.unary_distinct _ TVar TSort a g);[discriminate|eapply transitivity;[apply under,symmetry;exact shape|eapply and_right;apply here]].
Qed.
End ArithmeticFusedPathDeclarationSortOrigin.
Print Assumptions ArithmeticFusedPathDeclarationSortOrigin.neutral.
Print Assumptions ArithmeticFusedPathDeclarationSortOrigin.variable.
