(** A real pass on a retained application either follows its two rigid
    results or exposes the actual returned lambda, argument and contraction.
    The alternative comes from the least lifted pass, not a shape premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticWorkerBodyParallelProgram ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteInduction ArithmeticRetainedRouteSyntax ArithmeticApplicationRouteSplitSyntax ArithmeticApplicationRouteSplitSetup ArithmeticApplicationRouteSplitCopy ArithmeticApplicationRouteSuffix ArithmeticApplicationRootEvent ArithmeticFirstApplicationReturn ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticApplicationRouteSplitSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticApplicationRouteSplitSyntax.ArithmeticApplicationRouteSplitSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation app:=(binary TApp).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation seed:=ArithmeticApplicationRouteSplitSetup.seed.
Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation graph:=ArithmeticLiftedPassProgram.fact.
Local Abbreviation obs:=ArithmeticLiftedPassCases.observations.
Local Abbreviation dest:=ArithmeticLiftedPassProgram.dest.
Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Definition node (k:option ArithmeticWorkerBodyParallelProgram.rigid_shape):=match k with Some h=>ArithmeticLiftedPassProgram.Keep h|None=>ArithmeticLiftedPassProgram.Beta end.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition at_node G p d w n u a u' a' old s k (M:derives G (seed p))(D:derives G (Le (Succ d)(p 13)))(B:forall i,i<ArithmeticLiftedPassProgram.arity(node k)->derives G (Le(s i)(p 7)))
 (P:derives G (head p d w n u a))(O:derives G (kept p d w n u a old))(R:derives G (graph (p 6)(p 7)n u a u' a'))
 (N:derives G (Eq(s 0)n))(T:derives G (Eq (app(s 1)(s 2))u))(L:derives G (Eq(mark(s 5)(s 3)(s 4))a))(U:derives G (Eq(dest (node k)s)u'))(A:derives G (Eq(label (node k)s)a'))(F:derives G (obs(pass p)(node k)s)):derives G (output p (Succ d) w n u' a').
Proof.
 pose proof (transitivity _ _ _ _ T (and_left _ _ _ O)) as raw;pose proof (transitivity _ _ _ _ L (and_left _ _ _ (and_right _ _ _ O))) as deco;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ deco) as labs.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ O))) as fl;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ O))) as ar.
 assert (left:derives G (live p (p 12)d w (p 14)(p 17)(p 19)(s 0)(s 1)(s 3))) by (eapply ArithmeticFirstApplicationReturn.current;[apply symmetry;exact N|apply symmetry;eapply binary_first;exact raw|apply symmetry;eapply ArithmeticPairDeductions.first;exact labs|exact fl]).
 assert (right:derives G (live p (p 12)d w (p 14)(p 18)(p 20)(s 0)(s 2)(s 4))) by (eapply ArithmeticFirstApplicationReturn.current;[apply symmetry;exact N|apply symmetry;eapply binary_second;exact raw|apply symmetry;eapply ArithmeticPairDeductions.second;exact labs|exact ar]).
 destruct k as [h|].
 - eapply (ArithmeticApplicationRouteSplitSetup.keep G p (Succ d) w n u' a' (ArithmeticWorkerBodyParallelProgram.rigid h (s 7)(s 11))(s 8)(s 9)(s 10));[apply symmetry;exact U|eapply transitivity;[apply symmetry;exact A|apply ArithmeticCallCongruence.pair_equal;[eapply ArithmeticPairDeductions.first;exact deco|apply eq_reflexivity]]| |].
   + eapply ArithmeticFirstApplicationReturn.current;[exact N|apply eq_reflexivity|apply eq_reflexivity|eapply (ArithmeticOccurrenceRouteLive.sweep _ _ _ (p 13));[get M|exact D|exact left|eapply and_left;exact F]].
   + eapply ArithmeticFirstApplicationReturn.current;[exact N|apply eq_reflexivity|apply eq_reflexivity|eapply (ArithmeticOccurrenceRouteLive.sweep _ _ _ (p 13));[get M|exact D|exact right|eapply and_right;exact F]].
 - eapply (ArithmeticApplicationRootEvent.record G p d w n u' a' s);[exact M|exact B|exact N|exact U|exact A|exact F| | | |].
   + eapply ArithmeticFactTransport.transport;[|exact P];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;first [exact N|exact T|exact L]].
   + eapply ArithmeticFactTransport.transport;[|exact R];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;first [exact N|exact T|exact L|exact U|exact A]].
   + eapply (ArithmeticOccurrenceRouteLive.sweep _ _ _ (p 13));[get M|exact D|exact left|eapply and_left;exact F].
   + eapply (ArithmeticOccurrenceRouteLive.sweep _ _ _ (p 13));[get M|exact D|exact right|eapply and_left;eapply and_right;exact F].
Defined.
Local Ltac distinct E:=solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Definition retain G p d w n u a u' a' old (M:derives G (seed p))(H:derives G (Le(Succ d)(p 13)))(P:derives G (head p d w n u a))(O:derives G (kept p d w n u a old))(R:derives G (graph (p 6)(p 7)n u a u' a')):derives G (output p (Succ d) w n u' a').
Proof.
 eapply (ArithmeticLiftedPassCases.invert_bounded G (pass p) n u a u' a');[get M|exact R|].
 intros J f m k s b nn tt ll uu aa E;rewrite ArithmeticApplicationRouteSplitCopy.output_ren;pose proof (m _ M) as mm;rewrite ArithmeticApplicationRouteSplitSetup.seed_ren in mm;pose proof (m _ P) as pp;rewrite ArithmeticOccurrenceRouteInduction.head_ren in pp;pose proof (m _ R) as rr;rewrite ArithmeticLiftedPassProgram.fact_ren in rr.
 pose proof (m _ O) as oo;change (derives J (rename_formula f (body false p d w n u a old))) in oo;rewrite body_ren in oo.
 pose proof (transitivity _ _ _ _ tt (and_left _ _ _ oo)) as special.
 destruct k as [[]|[]|h|];try distinct special.
 - eapply (at_node _ _ _ _ _ _ _ _ _ (ren f old) s (Some h));[exact mm|exact (m _ H)|exact b|exact pp|exact oo|exact rr|exact nn|exact tt|exact ll|exact uu|exact aa|exact E].
 - eapply (at_node _ _ _ _ _ _ _ _ _ (ren f old) s None);[exact mm|exact (m _ H)|exact b|exact pp|exact oo|exact rr|exact nn|exact tt|exact ll|exact uu|exact aa|exact E].
Defined.
Definition at_branch G ret p d w n u a u' a' (M:derives G (seed p))(H:derives G (Le (Succ d)(p 13)))(P:derives G (head p d w n u a))(O:derives G (branch ret p d w n u a))(R:derives G (graph (p 6)(p 7)n u a u' a')):derives G (output p (Succ d) w n u' a').
Proof. eapply (open_branch G ret p d w n u a);[exact O|];intros J f s m b F;rewrite ArithmeticApplicationRouteSplitCopy.output_ren;pose proof (m _ M) as mm;rewrite ArithmeticApplicationRouteSplitSetup.seed_ren in mm;pose proof (m _ P) as pp;rewrite ArithmeticOccurrenceRouteInduction.head_ren in pp;pose proof (m _ R) as rr;rewrite ArithmeticLiftedPassProgram.fact_ren in rr;destruct ret;[eapply ArithmeticApplicationRouteSuffix.step;[exact mm|exact (m _ H)|exact b|exact F|exact rr]|eapply retain;[exact mm|exact (m _ H)|exact pp|exact F|exact rr]]. Defined.
Theorem sweep G p d w n u a u' a' (M:derives G (seed p))(H:derives G (Le(Succ d)(p 13)))(P:derives G (head p d w n u a))(O:derives G (output p d w n u a))(R:derives G (graph (p 6)(p 7)n u a u' a')):derives G (output p (Succ d) w n u' a').
Proof. eapply or_elim;[exact O|eapply (at_branch _ false);[apply under;exact M|apply under;exact H|apply under;exact P|apply here|apply under;exact R]|eapply (at_branch _ true);[apply under;exact M|apply under;exact H|apply under;exact P|apply here|apply under;exact R]]. Qed.
End ArithmeticApplicationRouteSplitSweep.
Print Assumptions ArithmeticApplicationRouteSplitSweep.sweep.
