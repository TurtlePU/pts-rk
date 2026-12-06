(** The anchored lambda equality writer at its literal three-child source node. *)
From Stdlib Require Import List Lia.
From ManuscriptLambdaTransport Require Selected Frame Ports.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptSignedBinders Require Transport.
From ManuscriptSignedAnchor Require Walk Entry.
From ManuscriptAnnotatedHandlers Require Select Visits Slot.
From ManuscriptMeasuredRules Require Generic.
From ManuscriptFinalMidpoint Require Endpoint.
From ManuscriptAnchoredApplication Require Endpoint.
From ManuscriptTaggedProduct Require Principal.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors
 ArithmeticTreeCodes ArithmeticSourcePremiseInduction ArithmeticEquality ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCallSyntax.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation k:=RuleGraph.lambda_eq.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation occ G e d C s x:=(Agreement.occurrence G(t e)(e 2)d C s x).
Local Abbreviation num e d n:=(fact(t e 1)(Succ(t e 0))Natural[d;n]).
Local Abbreviation packet e z n X Y:=(Evidence.packet(e 5)(e 6)z n X Y).
Lemma mark_at G v c b z (same:derives G(Eq b c))(old:derives G(Clock.mark v c z)):derives G(Clock.mark v b z).
Proof.
 pose(base:=Occurrence.position v(v 8)).
 pose(P:=ArithmeticBoundedDigits.digitF(shift_term(v 14))(shift_term(v 13))
   (ComparisonQuery.pos(shift_term base)(Var 0))(shift_term z)).
 pose(cast:=eq_subst G c b P(ArithmeticEquality.symmetry _ _ _ same)).
 unfold inst,P in cast;rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst in cast.
 unfold ComparisonQuery.pos in cast;cbn [subst_term]in cast;rewrite !ArithmeticEquality.instantiate_shift_term,!ArithmeticCallSyntax.numeral_subst in cast.
 exact(cast old).
Qed.
Lemma at_list (sync:Transport.service) G e c a cs n z X Y (w:Fold.world G e)(hist:derives G(Walk.history e c))
 (pos:derives G(Transport.loc e c))
 (root:derives G(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)cs))c))
 (kids:derives G(fact(e 1)(Succ(e 0))Children[cs;codes(RuleGraph.kids k a)]))
 (gd:derives G(RuleGraph.guard(e 0)(e 1)k a))(dn:derives G(num e(a 0)n))
 (cap:derives G(Le c(t e 8)))(mark:derives G(Clock.mark(t e)c z))
 (rw:derives G(Le z(e 3)))(sw:derives G(Le z(e 5)))
 (L:occ G e(a 0)(a 1)(lam(a 4)(a 7))X)(R:occ G e(a 0)(a 1)(lam(a 5)(a 8))Y):derives G(packet e z n X Y).
Proof.
 eapply(Ports.open_list k G e c a cs _ w hist pos(ManuscriptAnchoredApplication.Endpoint.cap _ _ _ w cap)root kids).
 intros J f m ps len shape slots;rewrite Evidence.moved.
 change(length ps=3)in len;destruct ps as [|p [|q [|u [|ax tail]]]];try discriminate len.
 pose(a':=act f a). pose(e':=act f e). pose(key:=Transport.root false a' p q u).
 change(derives J(Eq key(rn f c)))in shape.
 pose(w':=Fold.move _ _ _ _ m w). pose proof(m _ gd)as gd';rewrite Generic.guards in gd'.
 pose(cap':=left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ shape)(m _ cap)).
 pose proof(m _ pos)as loc;unfold Transport.loc,Entry.position in loc;rewrite PhysicalOccurrence.occurs_ren in loc.
 pose(site:=ManuscriptFinalMidpoint.Endpoint.carry _ _ _ _ _ shape loc).
 assert(input:Transport.inputs J false e' a' p q u).
 { split;[split;[split;[split|]|]|];[exact w'|exact gd'|exact cap'|exact site|].
   intros i ix;destruct(slots i ix)as [_ found tr _]. split;[exact found|].
   rewrite <-(TagInductionChildren.mapped_nth f(RuleGraph.kids k a)i),CutClause.kids_ren in tr;exact tr. }
 destruct(slots 1 ltac:(change(1<3);lia))as [_ _ body ih].
 change(derives J(fact(e' 1)(Succ(e' 0))Tree[q;rn f(ej(a 3)(ext(a 1)(a 4))(a 7)(a 8)(a 6))]))in body.
 change(derives J(Query.task e' q(rn f(ej(a 3)(ext(a 1)(a 4))(a 7)(a 8)(a 6)))))in ih.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticBinaryConstructors.binary_rename in body,ih.
 pose(cut:=Principal.strict J key (RuleGraph.label k a')(RuleGraph.key k a')[p;q;u] 1(eq_reflexivity _ key)).
 pose(leg:=Visits.Leg J e' key (a' 3)(ext(a' 1)(a' 4))(a' 7)(a' 8)(a' 6)q cut body ih).
 pose proof(m _ dn)as num';rewrite fact_rename in num'.
 pose proof(m _ mark)as mk;rewrite Clock.mark_ren in mk.
 pose(F:=Frame.Frame J e' a' p q u (rn f n)(rn f z)input leg num'
    (Frame.successor J e' a' (rn f n) w' gd' num')(mark_at _ _ _ _ _ shape mk)(m _ rw)(m _ sw)).
 apply(Selected.run sync J e' a' p q u _ _ _ _ F);
  first[pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m L)as o;rewrite ArithmeticBinaryConstructors.binary_rename in o;exact o|
        pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m R)as o;rewrite ArithmeticBinaryConstructors.binary_rename in o;exact o].
Qed.
Theorem rule (sync:Transport.service):Walk.branch RuleGraph.lambda_eq.
Proof.
 intros G e c a cs w hist pos root kids gd tests.
 change(derives G(Query.task e c(ej(a 0)(a 1)(lam(a 4)(a 7))(lam(a 5)(a 8))(pi(a 4)(a 6))))).
 apply Query.put;intros J f m v fits req;rewrite ArithmeticTypedSourceApplicationRules.ej_rename,!ArithmeticBinaryConstructors.binary_rename in req.
 destruct(Select.from_query _ _ _ _ _ _ _ _ _ req)as [dn cap mark rw sw L R].
 pose proof(m _ root)as shape;cbn [rename_formula]in shape;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren in shape.
 pose proof(m _ kids)as ls;rewrite fact_rename in ls;cbn [map]in ls;rewrite ArithmeticTypedSourceApplicationRules.codes_rename,CutClause.kids_ren in ls.
 pose proof(m _ hist)as prior;rewrite ManuscriptAnchoredApplication.Endpoint.history_ren in prior.
 pose proof(m _ pos)as loc;unfold Entry.position in loc;rewrite PhysicalOccurrence.occurs_ren in loc.
 pose proof(m _ gd)as g;rewrite Generic.guards in g.
 exact(at_list sync J(act f e)(rn f c)(act f a)(rn f cs)(v 5)(v 16)(v 6)(v 7)
   (Fold.move _ _ _ _ m w)prior loc shape ls g dn cap mark rw sw L R).
Qed.
Check rule : Transport.service -> Walk.branch RuleGraph.lambda_eq.
Print Assumptions rule.
