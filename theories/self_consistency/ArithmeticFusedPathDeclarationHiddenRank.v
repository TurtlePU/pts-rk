(** Form a variable codomain under the actual hidden domain. The compact
    domain read and lift extend the wide offset evidence by one binder,
    preserving the original lookup table throughout. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticCapturedBinderRows ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationHiddenBinder ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationVariableRank ArithmeticSourceSubstitutionReadbackPrice ArithmeticSuccessorDeductions
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicVariableDepth
 ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticTypingOffsetParameters ArithmeticTypedSourcePackets
 ArithmeticTypingContext ArithmeticTypedSourceLeafPackets ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Module ArithmeticFusedPathDeclarationHiddenRank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module S:=ArithmeticFusedPathDeclarationSortRanks.ArithmeticFusedPathDeclarationSortRanks.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Definition add G Q F T A budget v r n k C D u V U P dr h na ur c cv
 (ready:derives G(cfg Q F T A budget r))(credit:derives G(Le(iterate 1200 v)budget))(mp:derives G(conditions P))(size:derives G(bp P(iterate 1150 v)))
 (age:derives G(depth(r 0) k n))(lim:derives G(And(Le n(iterate 1150 v))(Le D(iterate 1150 v))))(prev:derives G(pt Q F r n k C D u V))
 (op:derives G(row P n k u U dr h na))(shift:derives G(fact(syntax_table P)(Succ(syntax_bound P))Shift[Zero;u;ur]))
 (formed:derives G(typed(dst F T A)n D na(srt c)))(grade:derives G(num(dst F T A)c cv)):derives G(ev Q F r(Succ n)(Succ k)(ext C U)(ext D na)ur).
Proof.
 pose(bn:=and_left _ _ _ lim). pose(bd:=and_right _ _ _ lim).
 pose(ba:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 (and_right _ _ _ op))(and_right _ _ _ size)).
 pose(fit:=S.extend_cost G v n D na bn bd ba). pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age).
 assert(small:derives G(Le(iterate 1150 v)budget))by(eapply transitive with(t:=iterate 1200 v);[apply height_monotone;lia|exact credit]).
 eapply(ArithmeticFusedPathDeclarationHiddenBinder.point G Q P F budget r n k C D u V U na dr h ur c cv);
 [field ready|exact mp|field ready|field ready|exact(transitive _ _ _ _ (and_left _ _ _ size)small)|field ready|exact age|
 eapply transitive;[eapply ArithmeticSuccessorDeductions.successor_monotone;exact cut|eapply transitive;[exact(and_left _ _ _ fit)|eapply transitive;[exact credit|apply increasing]]]|
 eapply transitive;[exact(and_right _ _ _ fit)|eapply transitive;[exact credit|apply increasing]]|
 eapply transitive;[exact bn|eapply transitive;[exact small|apply increasing]]|eapply transitive;[exact ba|eapply transitive;[exact small|apply increasing]]|
 exact prev|exact op|exact shift|exact formed|exact grade].
Qed.
Definition extend G Q F T A budget v r p q root s D C P U dr h na ur c cv
 (b:H.basis G Q F T A budget v r p q root s D C)(credit:derives G(Le(iterate 1200 v)budget))(mp:derives G(conditions P))(size:derives G(bp P(iterate 1150 v)))
 (op:derives G(row P(s 0)(s 2)(s 3)U dr h na))(shift:derives G(fact(syntax_table P)(Succ(syntax_bound P))Shift[Zero;s 3;ur]))
 (typed_dom:derives G(ty(dst F T A)(s 0)D na(srt c)))(grade:derives G(num Q c cv)):derives G(ev Q F r(Succ(s 0))(Succ(s 2))(ext(s 1)U)(ext D na)ur).
Proof.
 pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical b))). pose(st:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ (H.ready b)(H.frame b)(H.start b)hit).
 pose(w:=S.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ b). pose(box:=S.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ b).
 pose(nf:=S.normal G P(dst F T A)v(s 0)(s 2)(s 3)U dr h na mp(and_left _ _ _ (and_right _ _ _ (H.ready b)))size(H.funds b)op).
 pose(nv:=ArithmeticTypedSourceTransfer.numeric G Q(dst F T A)Natural[c;cv](H.inside b)grade).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ st))w)|].
 intros J g V m pt0;rewrite ArithmeticFusedSymbolicOffsetEvidence.ev_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ credit)as pay;cbn [rename_formula]in pay;rewrite iterate_rename in pay.
 pose proof(m _ size)as ps;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in ps.
 pose proof(m _ st)as pp;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in pp. pose proof(m _ box)as dims;cbn [rename_formula]in dims;rewrite iterate_rename in dims.
 pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 eapply(add J(rename_parameters g Q)(O.rename_parameters g F)(rn g T)(rn g A)(rn g budget)(rn g v)(ren g r)(rn g(s 0))(rn g(s 2))(rn g(s 1))(rn g D)(rn g(s 3))V(rn g U)(rename_parameters g P)(rn g dr)(rn g h)(rn g na)(rn g ur)(rn g c)(rn g cv)(H.ready step)pay ltac:(take m mp conditions_rename)ps (and_left _ _ _ pp)dims pt0);
 [take m op ArithmeticCapturedBinderRows.row_ren|take m shift fact_rename|apply and_intro;[pose proof(m _ typed_dom)as td;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in td;exact td|
 take m nf ArithmeticHereditaryNormalSyntax.normal_rename]|take m nv fact_rename].
Qed.
Theorem variable G Q F T A budget v r p q root s D C P U B a dr da na ur br db nb c cv d
 (b:H.basis G Q F T A budget v r p q root s D C)(credit:derives G(Le(iterate 1200 v)budget))(mp:derives G(conditions P))(size:derives G(bp P(iterate 1150 v)))
 (dom:derives G(row P(s 0)(s 2)(s 3)U dr da na))(shift:derives G(fact(syntax_table P)(Succ(syntax_bound P))Shift[Zero;s 3;ur]))
 (typed_dom:derives G(ty(dst F T A)(s 0)D na(srt c)))(grade:derives G(num Q c cv))(op:derives G(row P(Succ(s 0))(Succ(s 2))ur B br db nb))
 (orig:derives G(ty Q(Succ(Succ(s 0)))(ext(s 1)U)B(srt d)))(shape:derives G(Eq B(var a))):
 derives G(ty(dst F T A)(Succ(s 0))(ext D na)nb(srt d)).
Proof.
 pose(ev0:=extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b credit mp size dom shift typed_dom grade).
 pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical b))). pose(st:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ (H.ready b)(H.frame b)(H.start b)hit).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ st)).
 pose(box:=S.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ b).
 pose(ba:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 (and_right _ _ _ dom))(and_right _ _ _ size)).
 pose(dims:=S.extend_cost G v(s 0)D na(and_left _ _ _ box)(and_right _ _ _ box)ba).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact ev0|]. intros J g V m pt0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b). pose proof(m _ dims)as lim;cbn [rename_formula rename_term]in lim;rewrite ArithmeticBinaryConstructors.binary_rename,iterate_rename in lim.
 pose proof(m _ size)as ps;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in ps.
 pose(unit:=and_right _ _ _ (and_right _ _ _ pt0)). pose(Z:=dst(O.rename_parameters g F)(rn g T)(rn g A)).
 assert(formed:derives J(wf Z(Succ(rn g(s 0)))(ext(rn g D)(rn g na))))by
 (eapply ArithmeticTypingContext.typing_context;[exact(normal_model _ _ (and_left _ _ _ (and_right _ _ _ (H.ready step))))|pose proof(and_left _ _ _ unit)as ty0;rewrite ArithmeticBinaryConstructors.binary_rename in ty0;exact ty0]).
 pose proof(and_left _ _ _ (and_right _ _ _ pt0))as map1;rewrite !ArithmeticBinaryConstructors.binary_rename in map1.
 pose proof unit as uv;rewrite ArithmeticBinaryConstructors.binary_rename in uv.
 eapply(ArithmeticFusedPathDeclarationVariableRank.outside J(rename_parameters g Q)Z(rename_parameters g P)(rn g v)(Succ(rn g(s 0)))(ext(rn g(s 1))(rn g U))(Succ(rn g(s 2)))(rn g ur)(ext(rn g D)(rn g na))V(rn g B)(rn g a)(rn g d)(rn g br)(rn g db)(rn g nb));
 [field(H.ready step)|exact(and_left _ _ _ (and_right _ _ _ (H.ready step)))|take m mp conditions_rename|exact(H.inside step)|exact(H.small step)|exact ps|exact(H.funds step)|field lim|field lim|
 apply ArithmeticSuccessorDeductions.successor_monotone;exact(m _ cut)|exact formed|exact map1|exact uv|
 pose proof(m _ orig)as ti;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ti;exact ti|
 pose proof(m _ shape)as sh;cbn [rename_formula]in sh;rewrite ArithmeticArgumentPruning.unary_rename in sh;exact sh|take m op ArithmeticCapturedBinderRows.row_ren].
Qed.
End ArithmeticFusedPathDeclarationHiddenRank.
Print Assumptions ArithmeticFusedPathDeclarationHiddenRank.variable.
