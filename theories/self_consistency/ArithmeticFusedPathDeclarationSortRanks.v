(** A sort codomain is fixed by both substitutions in the dependent
    application square. Its two formation rows follow from the original
    sort rule in the ordinary and extended destination contexts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets
 ArithmeticTypedSourceTransfer ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicSortedChildren ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicProductReturn ArithmeticFusedSymbolicReachedSort
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticTypingContext ArithmeticTypingLocalConstructors ArithmeticTypingLeafValues ArithmeticSortEndpointTyping ArithmeticFusedCompactVariableOrigin ArithmeticAuxiliaryTypingConstructors
 ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticPairDeductions ArithmeticDiscreteOrder
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticTypedSourcePackets ArithmeticNormalizedProgram ArithmeticSuccessorDeductions ArithmeticContextInsertionSyntax ArithmeticExponentLaws.
Module ArithmeticFusedPathDeclarationSortRanks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module V:=ArithmeticFusedPathDeclarationNeutralVariables.ArithmeticFusedPathDeclarationNeutralVariables.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation parts:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Definition copy G Q Z v n D n0 E t c X z
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(size:derives G(bp Q v))(fund:derives G(radius v Z))
 (bn:derives G(Le n(iterate 1200 v)))(bd:derives G(Le D(iterate 1200 v)))(w:derives G(wf Z n D))
 (old:derives G(ty Q n0 E t X))(shape:derives G(Eq t(sort c)))(out:derives G(Eq(sort c)z)):derives G(typed Z n D z X).
Proof.
 assert(lit:derives G(ty Q n0 E(sort c)X))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 pose(type0:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)lit).
 pose(h:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G(normal_bound Q)(normal_table Q)ArithmeticNormalizedProgram.Typing[n0;E;sort c;X]2 lit).
 assert(bc:derives G(Le c(iterate 1200 v)))by
 (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply transitive;[exact h|eapply transitive;[exact(and_right _ _ _ size)|apply increasing]]]).
 assert(cost:derives G(Le(iterate 256(iterate 1200 v))(iterate 3413 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 pose(room:=ArithmeticSortEndpointTyping.funding G Z Q(iterate 1200 v)n D c mz mq(transitive _ _ _ _ cost(and_left _ _ _ fund))(transitive _ _ _ _ cost(and_right _ _ _ fund))bn bd bc).
 pose(value:=ArithmeticSortEndpointTyping.any_context G Z Q n D n0 E c X room w lit).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ value)];eqs|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ value)];eqs].
Qed.
Definition extend_cost G v n D a (bn:derives G(Le n(iterate 1150 v)))(bd:derives G(Le D(iterate 1150 v)))(ba:derives G(Le a(iterate 1150 v))):
 derives G(And(Le(Succ n)(iterate 1200 v))(Le(ext D a)(iterate 1200 v))).
Proof.
 pose(args:=fun i:nat=>match i with 0=>D|_=>a end).
 assert(all:forall i,derives G(Le(args i)(iterate 1150 v)))by(intros[|i];assumption).
 pose proof(expression_bound (ext(Var 0)(Var 1))G args(iterate 1150 v)all)as e;rewrite ArithmeticContextInsertionSyntax.binary_subst in e.
 apply and_intro.
 - eapply transitive;[eapply ArithmeticSuccessorDeductions.successor_monotone;exact bn|].
   eapply transitive with(t:=iterate 1(iterate 1150 v));[apply ArithmeticExponentLaws.lower|rewrite <-(iterate_add 1 1150);apply height_monotone;lia].
 - eapply transitive;[exact e|rewrite <-iterate_add;apply height_monotone;vm_compute;lia].
Qed.
Definition dimensions G Q F T A budget v r p q root s D C (b:H.basis G Q F T A budget v r p q root s D C):
 derives G(And(Le(s 0)(iterate 1150 v))(Le D(iterate 1150 v))).
Proof.
 pose(l:=H.physical b). pose(st:=and_left _ _ _ l). pose(win:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ l))).
 pose(bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st). pose(small:=and_right _ _ _ (H.small b)).
 apply and_intro;[eapply transitive;[field bounds|eapply transitive;[exact small|apply increasing]]|].
 eapply transitive;[eapply ArithmeticFusedSymbolicTargetWindow.bound;[exact win|field bounds]|eapply transitive;[apply(monotone 128);exact small|apply height_monotone;lia]].
Qed.
Definition wf_here G Q F T A budget v r p q root s D C (b:H.basis G Q F T A budget v r p q root s D C):derives G(wf(dst F T A)(s 0)D).
Proof.
 eapply ArithmeticTypingContext.typing_context;[exact(normal_model _ _ (and_left _ _ _ (and_right _ _ _ (H.ready b))))|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (H.physical b)))))]. Qed.
Definition normal G Q Z v n k u U ar h a (mq:derives G(conditions Q))(mz:derives G(conditions Z))(size:derives G(bp Q(iterate 1150 v)))(room:derives G(radius v Z))
 (op:derives G(row Q n k u U ar h a)):derives G(ArithmeticHereditaryNormalSyntax.normal Z n a).
Proof.
 assert(cost:derives G(Le(iterate 256(iterate 128(normal_bound Q)))(iterate 3413 v))).
 {eapply transitive;[apply(monotone 256),monotone;exact(and_right _ _ _ size)|rewrite <-!iterate_add;apply height_monotone;lia]. }
 assert(low:derives G(Le(iterate 1150 v)(iterate 3413 v)))by(apply height_monotone;lia).
 assert(i:derives G(inc Q Z))by(apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mq|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mz|apply and_intro;
 eapply transitive;[exact(and_left _ _ _ size)|eapply transitive;[exact low|exact(and_left _ _ _ room)]|exact(and_right _ _ _ size)|eapply transitive;[exact low|exact(and_right _ _ _ room)]]]]).
 eapply ArithmeticFusedSymbolicProductReturn.normal;[exact mq|exact mz|exact i|apply and_intro;eapply transitive;[exact cost|exact(and_left _ _ _ room)|exact cost|exact(and_right _ _ _ room)]|exact op].
Qed.
Definition codomain G Q F T A budget v r p q root s D C K j f a U B c cv d dv x hc ha ur ar br da db na nb cb
 (b:H.basis G Q F T A budget v r p q root s D C)(mk:derives G(conditions K))(small:derives G(bp K(iterate 1150 v)))
 (src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))
 (dom:derives G(row K(s 0)(s 2)(s 3)U ar da na))(cod:derives G(row K(Succ(s 0))(Succ(s 2))ur B br db nb))
 (shape:derives G(Eq B(sort cb)))(formed:derives G(ty(dst F T A)(s 0)D na(sort c))):derives G(V.ranks(dst F T A)(s 0)D na nb(s 11)c d).
Proof.
 pose(mq:=and_left _ _ _ (H.ready b)). pose(mz:=and_left _ _ _ (and_right _ _ _ (H.ready b))). pose(Z:=dst F T A).
 pose(box:=dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ b). pose(bn:=and_left _ _ _ box). pose(bd:=and_right _ _ _ box).
 pose(ba:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 (and_right _ _ _ dom))(and_right _ _ _ small)).
 pose(exts:=extend_cost G v(s 0)D na bn bd ba). pose(nf:=normal _ _ _ _ _ _ _ _ _ _ _ mk mz small(H.funds b)dom).
 pose(cost:=ArithmeticFusedSymbolicSortedChildren.wf_price G(iterate 1150 v)(s 0)D na bn bd ba).
 assert(pay:derives G(Le(iterate 256(iterate 1150 v))(iterate 3413 v)))by(rewrite <-iterate_add;apply height_monotone;lia).
 assert(above:derives G(wf Z(Succ(s 0))(ext D na)))by(eapply(ArithmeticTypingLocalConstructors.wf_extension G _ _ _ _ (s 0)D na c cv);
 [exact(normal_model _ _ mz)|exact(original_model _ _ mz)|exact formed|exact nf|eapply(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ (H.inside b));field src|
 exact(transitive _ _ _ _ cost(transitive _ _ _ _ pay(and_right _ _ _ (H.funds b))))]).
 pose(orig:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))).
 pose(last:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mk cod shape).
 assert(cls:derives G(row Q(Succ(s 0))Zero a B x hc(s 5)))by(apply and_intro;field src).
 pose(first:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mq cls shape).
 pose(phys:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (H.physical b))))))).
 pose(final:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mq phys(symmetry _ _ _ first)).
 apply and_intro;[exact formed|apply and_intro].
 - exact(and_left _ _ _ (copy G Q Z v(Succ(s 0))(ext D na)(Succ(Succ(s 0)))(ext(s 1)U)B cb(sort d)nb mq mz(H.small b)(H.funds b)(and_left _ _ _ exts)(and_right _ _ _ exts)above orig shape last)).
 - eapply and_left;eapply(copy G Q Z v(s 0)D(Succ(Succ(s 0)))(ext(s 1)U)B cb(sort d)(s 11)mq mz(H.small b)(H.funds b));
 [eapply transitive;[exact bn|apply height_monotone;lia]|eapply transitive;[exact bd|apply height_monotone;lia]|eapply wf_here;exact b|exact orig|exact shape|exact final].
Qed.
Definition both G Q F T A budget v r p q root s D C j f a U B c cv d dv x hc ha ca cb
 (b:H.basis G Q F T A budget v r p q root s D C)(src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))
 (domain:derives G(Eq U(sort ca)))(body:derives G(Eq B(sort cb))):V.applications G(dst F T A)s D v U B c d.
Proof.
 intros J g K ur ar br da db na nb m mk small shift left right.
 pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b). pose proof(m _ src)as fields;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in fields.
 pose proof(m _ body)as sb;cbn [rename_formula]in sb;rewrite ArithmeticArgumentPruning.unary_rename in sb.
 pose proof(m _ domain)as sa;cbn [rename_formula]in sa;rewrite ArithmeticArgumentPruning.unary_rename in sa.
 pose(orig:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fields)))).
 pose(box:=dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ step). pose(last:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mk left sa).
 eapply(codomain J(rename_parameters g Q)(O.rename_parameters g F)(rn g T)(rn g A)(rn g budget)(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)K(rn g j)(rn g f)(rn g a)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)ur ar br da db na nb(rn g cb)step mk small fields left right sb).
 eapply and_left;eapply(copy J(rename_parameters g Q)(dst(O.rename_parameters g F)(rn g T)(rn g A))(rn g v)(rn g(s 0))(rn g D)(Succ(rn g(s 0)))(rn g(s 1))(rn g U)(rn g ca)(sort(rn g c))na);
 [field(H.ready step)|exact(and_left _ _ _ (and_right _ _ _ (H.ready step)))|exact(H.small step)|exact(H.funds step)|
 eapply transitive;[exact(and_left _ _ _ box)|apply height_monotone;lia]|eapply transitive;[exact(and_right _ _ _ box)|apply height_monotone;lia]|
 exact(wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ step)|exact orig|exact sa|exact last].
Qed.
End ArithmeticFusedPathDeclarationSortRanks.
Print Assumptions ArithmeticFusedPathDeclarationSortRanks.codomain.
Print Assumptions ArithmeticFusedPathDeclarationSortRanks.both.
