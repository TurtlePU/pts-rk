(** The same telescope invariant travels through every nested product
    domain and codomain. Only the codomain adds a declaration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetTemplate ArithmeticFusedSymbolicOffsetBinder ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSortedEdge
 ArithmeticFusedSymbolicSortedPathInvariant ArithmeticFusedSymbolicSortedLeaves ArithmeticParallelPassObservation ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCapturedBinderRead.
Module ArithmeticFusedSymbolicOffsetProductPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation at0:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation st:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation edge:=ArithmeticFusedSymbolicSortedEdge.link. Local Abbreviation path:=ArithmeticFusedSymbolicSortedGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSortedGraph.vertex.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition hop G Q F T A budget r Z p side s v a b (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (old:derives G(st Q Z p s))(child:derives G(st Q Z p v))(step:derives G(edge side Q s v a b))
 (start:derives G(at0 Q F r (s 1)(s 3)(s 2)(s 12)(s 4))):derives G(at0 Q F r (v 1)(v 3)(v 2)(v 12)(v 4)).
Proof.
 pose (branch:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ step))).
 destruct side.
 - assert (n:derives G(Eq(v 1)(Succ(s 1)))) by field branch. assert (c:derives G(Eq(v 2)(ext(s 2)a))) by field branch.
   pose (ct:=ArithmeticFusedSymbolicSortedLeaves.source _ _ _ _ _ child).
   pose (bounds:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Succ(v 1);v 2;v 5;srt(v 6)]i ct)).
   eapply (ArithmeticFusedSymbolicOffsetTemplate.transport G Q F r (Succ(s 1))(Succ(s 3))(ext(s 2)a)(ext(s 12)b)(v 4));
   [apply symmetry;exact n|apply symmetry;field branch|apply symmetry;exact c|apply symmetry;field branch|apply eq_reflexivity|].
   eapply (ArithmeticFusedSymbolicOffsetBinder.observed G Q F T A budget r false p (s 1)(s 3)(s 2)(s 12)(s 4)(s 5)a(v 5)(s 7)(s 8)(s 9)b(v 9)(s 10)(s 11)(v 4));
   [exact ready|exact start|eapply left_equality;[exact n|exact (ArithmeticCallBounds.forget_successor _ _ _ (bounds 0))]|eapply left_equality;[exact c|exact (bounds 1)]|field branch|apply and_intro;[exact fr|field old]|field branch|field branch].
 - eapply (ArithmeticFusedSymbolicOffsetTemplate.transport G Q F r (s 1)(s 3)(s 2)(s 12)(s 4));try (apply symmetry;field branch);exact start.
Qed.
Definition travel G Q F T A budget r Z p root s (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (original:derives G(st Q Z p root))(base:derives G(at0 Q F r (root 1)(root 3)(root 2)(root 12)(root 4)))(hit:derives G(path Q Z p (vertex root)s)):
 derives G(at0 Q F r (s 1)(s 3)(s 2)(s 12)(s 4)).
Proof.
 pose (formula:=ArithmeticFusedSymbolicOffsetTemplate.template 13 Q F r 1 3 2 12 4).
 rewrite <-(ArithmeticFusedSymbolicOffsetTemplate.eval0 13 1 3 2 12 4 Q F r s ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
 eapply (ArithmeticFusedSymbolicSortedPathInvariant.travel G Q Z p root s formula Var);[apply ArithmeticFusedSymbolicOffsetSite.bounded_site|exact original|unfold formula;rewrite ArithmeticFusedSymbolicOffsetTemplate.eval0 by lia;exact base|exact hit|].
 intros J f side u v a b m old kid ed before;unfold formula in before|-*;rewrite ArithmeticFusedSymbolicOffsetTemplate.eval in before|-* by lia.
 eapply (hop J (rename_parameters f Q)(ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(rename_parameters f Z)(ren f p)side u v a b);
 [rewrite <-ArithmeticFusedSymbolicOffsetSite.config_ren;apply m;exact ready|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply m;exact fr|exact old|exact kid|exact ed|exact before].
Qed.
End ArithmeticFusedSymbolicOffsetProductPath.
Print Assumptions ArithmeticFusedSymbolicOffsetProductPath.travel.
