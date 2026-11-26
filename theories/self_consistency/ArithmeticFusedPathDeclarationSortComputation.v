(** A sort produced by the hidden application substitution either comes
    from a literal sort/selected variable or from a paid application read.
    The latter has a lambda operand and strictly positive domain rank. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticFusedPathDeclarationSortOrigin ArithmeticFusedPathDeclarationSortedApplication
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicVariableSource ArithmeticSubstitutionVariableCases ArithmeticNaturalInjectivity ArithmeticTypedSourceLeafPackets
 ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticDevelopedNormalDigit ArithmeticFactTransport ArithmeticCapturedBetaEndpoint
 ArithmeticTypedHeadCases ArithmeticCapturedApplicationSubstitution ArithmeticCapturedInnerReadCases ArithmeticFusedSymbolicReachedSort ArithmeticTypedSort ArithmeticFusedSpineImages
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingInversion ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticNormalizedProgram ArithmeticDiscreteOrder.
Module ArithmeticFusedPathDeclarationSortComputation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module E:=ArithmeticFusedPathDeclarationSortOrigin.ArithmeticFusedPathDeclarationSortOrigin. Module A:=ArithmeticFusedPathDeclarationApplicationSource.ArithmeticFusedPathDeclarationApplicationSource.
Module S:=ArithmeticFusedPathDeclarationSortedApplication.ArithmeticFusedPathDeclarationSortedApplication. Module R:=ArithmeticCapturedInnerReadCases.ArithmeticCapturedInnerReadCases.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation op:=ArithmeticCapturedBinderRows.row.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation sub Q u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;u;t;x]).
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac compose_facts:=repeat first[rewrite ArithmeticCapturedBetaEndpoint.model_comp in *|rewrite ArithmeticEquality.rename_term_comp in *].
Definition variable G Q N n D u B a T x h g (mq:derives G(conditions Q))(mn:derives G(conditions N))(nu:derives G(nf N n u))
 (tb:derives G(ty Q(Succ n)D B T))(row:derives G(op Q n Zero u B x h(srt g)))(shape:derives G(Eq B(var a))):derives G(E.choice B u g).
Proof.
 eapply(ArithmeticFusedSymbolicVariableSource.select G Q n D Zero u B a T x h(srt g)_ mq tb row shape);intros J f kind i b m branch;rewrite E.choice_ren.
 pose proof(m _ shape)as lit;cbn[rename_formula]in lit;rewrite ArithmeticArgumentPruning.unary_rename in lit.
 rewrite ArithmeticArgumentPruning.unary_rename in branch. pose(P:=rename_parameters f Q).
 pose proof(m _ mq)as mp;rewrite conditions_rename in mp. destruct kind.
 - apply false_elim. eapply(ArithmeticTreeDeductions.unary_distinct _ TVar TSort (rn f a)(rn f g));[discriminate|field branch].
 - pose(tag:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ (original_model _ _ mp)(and_left _ _ _ branch)(ArithmeticTypedSourceLeafPackets.zero_value _ _ mp)).
   apply or_right,and_intro;[eapply transitivity;[exact lit|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact tag]]|].
   eapply(ArithmeticDevelopedNormalDigit.identity J(rename_parameters f N)P(rn f n)(rn f u)(rn f h)(srt(rn f g)));[take m mn conditions_rename|exact mp|take m nu ArithmeticHereditaryNormalSyntax.normal_rename|field branch].
 - apply false_elim. eapply(ArithmeticTreeDeductions.unary_distinct _ TVar TSort b(rn f g));[discriminate|field branch].
Qed.
Definition lambda_rank G Q n D u U c cv (mq:derives G(conditions Q))(tu:derives G(ty Q n D u U))(su:derives G(ty Q n D U(srt c)))(nc:derives G(num Q c cv))
 (hit:derives G(lambda u)):derives G(Le(Succ Zero)cv).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact hit];unfold ArithmeticQuantifierBlocks.raise.
 pose(f:=fun i=>2+i). pose(P:=rename_parameters f Q). match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G u F)end.
 pose proof(m _ mq)as mp;rewrite conditions_rename in mp. pose proof(m _ tu)as at0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in at0.
 assert(lt0:derives J(ty P(rn f n)(rn f D)(lam(Var 1)(Var 0))(rn f U)))by(eapply ArithmeticFactTransport.transport;[|exact at0];repeat first[split|exact tt|apply eq_reflexivity|apply here]).
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticTypingInversion.typing_invert J TLam _ _ _ _ _ (rn f n)(rn f D)_ (rn f U)(normal_model _ _ mp)lt0)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose(g:=fun i=>11+i). match goal with |-derives (?F::?K) _=>pose(L:=F::K);pose(more:=ArithmeticSourceModelWitnesses.under_block 11 J(normal_bound P)F);pose(inst:=here K F)end.
 pose proof(ArithmeticRelativeHornArguments.argument L ArithmeticNormalizedProgram.typing_lambda _ _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [Var 0;Var 1;lam(Var 2)(Var 3);pi(Var 4)(Var 5)][rn f n;rn f D;lam(Var 1)(Var 0);rn f U]3 eq_refl inst)as classifier.
 pose(fg:=fun i=>g(f i)). pose(both:=join _ _ _ _ _ m more). pose proof(both _ su)as sorted;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in sorted.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(S.positive L(rename_parameters fg Q)(rn fg n)(rn fg D)(Var 4)(Var 5)(rn fg c)(rn fg cv));[take both mq conditions_rename|unfold num in *;take both nc fact_rename|].
 eapply ArithmeticFactTransport.transport;[|exact sorted];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;cbn[nth]in classifier;unfold ArithmeticClauseFormula.up in classifier;rewrite ArithmeticEquality.rename_term_comp in classifier;exact classifier].
Qed.
Definition read_kind (kind:bool):=if kind then R.Beta else R.Left.
Definition residual G Q n B u x h g X:=forall J f F A fr ar kind w,mv G J f->derives J(Eq(rn f B)(app F A))->
 derives J(Eq(rn f x)(app fr ar))->derives J(sub(rename_parameters f Q)(rn f u)F fr)->derives J(sub(rename_parameters f Q)(rn f u)A ar)->
 derives J(R.result(read_kind kind)(rename_parameters f Q)(rn f n)fr ar(rn f h)(srt(rn f g))w)->derives J(rename_formula f X).
Definition compute G Q n B u x h g F A X (mq:derives G(conditions Q))(row:derives G(op Q n Zero u B x h(srt g)))(lit:derives G(Eq B(app F A)))
 (use:residual G Q n B u x h g X):derives G X.
Proof.
 eapply ArithmeticCapturedApplicationSubstitution.project;[exact mq|exact lit|exact(and_left _ _ _ row)|]. intros J f fr ar m exy left right.
 pose proof(m _ row)as rr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in rr.
 pose(P:=rename_parameters f Q). assert(read:derives J(rd P(rn f n)(app fr ar)(rn f h)(srt(rn f g))))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ rr)];eqs).
 eapply(R.trace J P(rn f n)fr ar(rn f h)(srt(rn f g))_ ltac:(take m mq conditions_rename)read). intros L c kind w more path.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. pose(fg:=fun i=>c(f i)). pose(move:=join _ _ _ _ _ m more).
 pose proof(move _ lit)as body;cbn[rename_formula]in body;rewrite ArithmeticBinaryConstructors.binary_rename in body.
 pose proof(more _ exy)as output;cbn[rename_formula]in output;rewrite ArithmeticBinaryConstructors.binary_rename in output.
 pose proof(more _ left)as fl;rewrite fact_rename in fl. pose proof(more _ right)as al;rewrite fact_rename in al.
 change(derives L(sub(rename_parameters c P)(rn c(rn f u))(rn c(rn f F))(rn c fr)))in fl.
 change(derives L(sub(rename_parameters c P)(rn c(rn f u))(rn c(rn f A))(rn c ar)))in al.
 unfold P in fl,al,path;rewrite ArithmeticArgumentPruning.unary_rename in path;compose_facts. destruct kind.
 - apply false_elim. eapply(ArithmeticTreeDeductions.unary_distinct _ TSort TApp (rn fg g)_);[discriminate|exact(and_left _ _ _ path)].
 - exact(use L fg(rn fg F)(rn fg A)(rn c fr)(rn c ar)true w move body output fl al path).
 - exact(use L fg(rn fg F)(rn fg A)(rn c fr)(rn c ar)false w move body output fl al path).
Qed.
Definition lambda_or_rigid G Q N j n D f u g U B c cv d dv x h p (mq:derives G(conditions Q))(mn:derives G(conditions N))
 (orig:derives G(A.mixture Q N j n D f u(srt g)U B c cv d dv x h p)):
 derives G(Or(E.choice B u g)(And(lambda u)(Le(Succ Zero)cv))).
Proof.
 eapply or_elim;[apply(classical G(lambda u))|apply or_right,and_intro;[apply here|]|apply or_left].
 - pose(tu:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ orig)))).
   pose(su:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ orig)))).
   eapply(lambda_rank _ Q n D u U c cv);[apply under;exact mq|apply under;exact tu|apply under;exact su|apply under;field orig|apply here].
 - exact(E.neutral _ Q N j n D f u g U B c cv d dv x h p (under _ _ _ mq)(under _ _ _ mn)(here _ _)(under _ _ _ orig)).
Qed.
Theorem zero_domain G Q N j n D f u g U B c cv d dv x h p (mq:derives G(conditions Q))(mn:derives G(conditions N))
 (orig:derives G(A.mixture Q N j n D f u(srt g)U B c cv d dv x h p))(z:derives G(Eq cv Zero)):derives G(E.choice B u g).
Proof.
 eapply or_elim;[exact(lambda_or_rigid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq mn orig)|apply here|apply false_elim].
 eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible _ Zero)|eapply right_equality;[apply under;exact z|eapply and_right;apply here]].
Qed.
Definition paid G Q n B u x h g cv X:=forall J f F A fr ar kind w,mv G J f->derives J(lambda(rn f u))->derives J(Le(Succ Zero)(rn f cv))->
 derives J(Eq(rn f B)(app F A))->derives J(Eq(rn f x)(app fr ar))->derives J(sub(rename_parameters f Q)(rn f u)F fr)->derives J(sub(rename_parameters f Q)(rn f u)A ar)->
 derives J(R.result(read_kind kind)(rename_parameters f Q)(rn f n)fr ar(rn f h)(srt(rn f g))w)->derives J(rename_formula f X).
Theorem nonrigid G Q N j n D f u g U B c cv d dv x h p X (mq:derives G(conditions Q))(mn:derives G(conditions N))
 (orig:derives G(A.mixture Q N j n D f u(srt g)U B c cv d dv x h p))(missing:derives G(Not(E.choice B u g)))(use:paid G Q n B u x h g cv X):derives G X.
Proof.
 pose(row0:=(and_intro G (sub Q u B x)(rd Q n x h(srt g))ltac:(field orig)ltac:(field orig))).
 pose(tb:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ orig))))).
 pose(nu:=and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ orig)))).
 assert(credit:derives G(And(lambda u)(Le(Succ Zero)cv))).
 {eapply or_elim;[exact(lambda_or_rigid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq mn orig)|apply false_elim;eapply imp_elim;[apply under;exact missing|apply here]|apply here]. }
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ n)(binary GExtend D U)B(srt d)X mq tb).
 - intros J a flag name m shape. apply false_elim. eapply imp_elim;[pose proof(m _ missing)as absent;unfold Not in absent;cbn[rename_formula]in absent;rewrite E.choice_ren in absent;exact absent|].
   pose proof(m _ row0)as ro;change(derives J(rename_formula a(op Q n Zero u B x h(srt g))))in ro;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in ro.
   pose proof(m _ mq)as mm;rewrite conditions_rename in mm. destruct flag.
   + eapply(variable J(rename_parameters a Q)(rename_parameters a N)(rn a n)(binary GExtend(rn a D)(rn a U))(rn a u)(rn a B)name(srt(rn a d))(rn a x)(rn a h)(rn a g));[exact mm|take m mn conditions_rename|take m nu ArithmeticHereditaryNormalSyntax.normal_rename| |exact ro|exact shape].
     pose proof(m _ tb)as tt0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in tt0;exact tt0.
   + apply or_left. eapply transitivity;[exact shape|exact(ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mm ro shape)].
 - intros J a kind l r m shape. pose proof(m _ orig)as so;rewrite A.mixture_ren,ArithmeticArgumentPruning.unary_rename in so.
   pose proof(m _ mq)as mm;rewrite conditions_rename in mm. destruct kind.
   + apply false_elim. eapply imp_elim;[eapply(S.excludes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r false);[exact mm|exact so]|exact shape].
   + apply false_elim. eapply imp_elim;[eapply(S.excludes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r true);[exact mm|exact so]|exact shape].
   + pose proof(m _ row0)as ro;change(derives J(rename_formula a(op Q n Zero u B x h(srt g))))in ro;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in ro.
     eapply(compute J(rename_parameters a Q)(rn a n)(rn a B)(rn a u)(rn a x)(rn a h)(rn a g)l r _ mm ro shape).
     intros L i F A0 fr ar path w more lit res left right trace. rewrite ArithmeticDomainSyntax.rename_formula_comp.
     pose(ai:=fun y=>i(a y)). pose(all:=join _ _ _ _ _ m more). compose_facts.
     exact(use L ai F A0 fr ar path w all ltac:(take all (and_left _ _ _ credit) ArithmeticTypedEnvironmentSyntax.lambda_rename) (all _ (and_right _ _ _ credit)) lit res left right trace).
Qed.
End ArithmeticFusedPathDeclarationSortComputation.
Print Assumptions ArithmeticFusedPathDeclarationSortComputation.compute.
Print Assumptions ArithmeticFusedPathDeclarationSortComputation.zero_domain.
Print Assumptions ArithmeticFusedPathDeclarationSortComputation.nonrigid.
