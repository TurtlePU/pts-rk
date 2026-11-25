(** Recover both component grades when a genuinely contracted body starts
    with a second lambda. Its body uses the actual shifted argument and
    successor cutoff in the underlying substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport
 ArithmeticPairDeductions ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformLambdaView ArithmeticUniformStampObservers
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticOffsetGradeRecovery
 ArithmeticRankStampShiftSupply ArithmeticFusedSymbolicGuardedCopyGrade ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicRetainedGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation ps:=ArithmeticUniformRankedNodes.pars. Local Abbreviation lim:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation part:=ArithmeticUniformLambdaView.parts.
Local Abbreviation sel p n k t l g:=(ArithmeticSelectedStampProgram.selected (p 9)(guard p) n k t l g).
Local Abbreviation scoped p n t:=(ArithmeticCheckerFacts.fact (p 3)(Succ(p 1)) Scope [n;t]).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Definition below G p q box d n x l g h shifted cap m t b i f e N u a j flag k
 (P:derives G (models p))(Q:derives G (models q))(M:derives G (cm box))
 (arg:derives G (row p d n x l g h))(scope:derives G (scoped p n x))
 (lift:derives G (ArithmeticOccurrenceBinderAction.raised box x shifted))
 (old:derives G (row p cap m t b i f))(new:derives G (row q e N u a j flag))
 (copied:derives G (move box k shifted l t b u a))(selected:derives G (sel p m k t b g)):derives G (Eq i j).
Proof.
 eapply (ArithmeticRankStampShiftSupply.fresh G (lim p)(p 4)(p 3)(Succ(p 1))(p 1)(p 3)(box 0)(box 1) d n x l g h Zero shifted);
 [get P|get arg|get P|get M|apply zero|exact scope|exact lift|].
 intros J z A B Z mv rm rank0 scope0 arg0.
 pose proof (mv _ P) as pp;rewrite ArithmeticUniformStampObservers.models_ren in pp.
 pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 pose proof (mv _ old) as oo;rewrite ArithmeticUniformStampObservers.row_ren in oo.
 pose proof (mv _ new) as nn;rewrite ArithmeticUniformStampObservers.row_ren in nn.
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof (mv _ copied) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
 pose proof (mv _ selected) as ss;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in ss.
 pose (P0:=ren z p);pose (Q0:=ren z q).
 eapply (ArithmeticFusedSymbolicGuardedCopyGrade.copy J (ps P0)(rn z cap)(rn z m)(rn z t)(rn z b)(rn z i)(rn z f)
 (ArithmeticOffsetGradeRecovery.table (ArithmeticRankStampShiftSupply.size (rn z(lim p)) A) Z B (Succ A))
 (rn z d)(Succ(rn z n))(rn z shifted)(rn z l)(rn z g)(rn z h)(ps Q0)(rn z e)(rn z N)(rn z u)(rn z a)(rn z j)(rn z flag)
 (ren z box)(rn z k)(guard P0)(P0 9)(ArithmeticOffsetShiftEnvelopes.limit(P0 1))(P0 6)(rn z m));[get pp|get oo|exact rank0|exact arg0|get qq|get nn|exact mm|exact cp|exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pp)))))|get pp|exact ss].
Qed.
Definition through G p q box d n x l g h m D t label root ll rr dg bg dom df bf e N B u copiedLabel out al bl i j dom0 af hf k
 (P:derives G (models p))(Q:derives G (models q))(M:derives G (cm box))
 (arg:derives G (row p d n x l g h))(scope:derives G (scoped p n x))
 (old:derives G (part p d m D t label root ll rr dg bg dom df bf))
 (new:derives G (part q e N B u copiedLabel out al bl i j dom0 af hf))
 (action:derives G (move box k x l (lam D t) label (lam B u) copiedLabel))
 (selected:derives G (sel p m k (lam D t) label g)):derives G (And (Eq dom dom0)(Eq bg j)).
Proof.
 pose (E:=and_left _ _ _ old).
 assert (cp:derives G (move box k x l (lam D t)(bind root dom ll rr)(lam B u) copiedLabel)).
 { apply and_intro;[eapply and_left;exact action|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact action];repeat first [split|exact tt|apply eq_reflexivity|exact E]]. }
 assert (sl:derives G (sel p m k (lam D t)(bind root dom ll rr) g)) by (eapply ArithmeticFactTransport.transport;[|exact selected];repeat first [split|exact tt|apply eq_reflexivity|exact E]).
 pose (body:=and_right _ _ _ (ArithmeticSelectedStampViews.binder G (guard p)(p 9)(ArithmeticOffsetShiftEnvelopes.limit(p 1))(p 6) m k D t ll rr root dom g true ltac:(get P) sl)).
 eapply (ArithmeticOccurrenceBinderAction.children G box k x l D t ll rr root dom (lam B u) copiedLabel);[exact M|exact cp|].
 intros J z A0 t0 l0 r0 x' mv et el images;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 pose proof (mv _ new) as nn;rewrite ArithmeticUniformLambdaView.parts_ren in nn.
 pose (deco:=transitivity _ _ _ _ (symmetry _ _ _ el) (and_left _ _ _ nn)).
 pose (header:=ArithmeticPairDeductions.first _ _ _ _ _ deco);pose (kids:=ArithmeticPairDeductions.second _ _ _ _ _ deco).
 pose (rawBody:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et).
 pose (actual:=and_right _ _ _ (and_right _ _ _ images)).
 assert (copied0:derives J (move (ren z box)(Succ(rn z k)) x' (rn z l)(rn z t)(rn z rr)(rn z u)(rn z bl))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact actual]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact actual]];
   repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact rawBody|eapply ArithmeticPairDeductions.second;exact kids]. }
 pose proof (mv _ P) as pp;rewrite ArithmeticUniformStampObservers.models_ren in pp.
 pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof (mv _ arg) as aa;rewrite ArithmeticUniformStampObservers.row_ren in aa.
 pose proof (mv _ scope) as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc.
 pose proof (mv _ old) as oo;rewrite ArithmeticUniformLambdaView.parts_ren in oo.
 pose proof (mv _ body) as ss;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in ss.
 cbn [rename_formula];apply and_intro;[eapply ArithmeticPairDeductions.second;exact header|].
 eapply (below J (ren z p)(ren z q)(ren z box)(rn z d)(rn z n)(rn z x)(rn z l)(rn z g)(rn z h) x'
 (rn z d)(Succ(rn z m))(rn z t)(rn z rr)(rn z bg)(rn z bf)(rn z e)(Succ(rn z N))(rn z u)(rn z bl)(rn z j)(rn z hf)(Succ(rn z k)));
 [exact pp|exact qq|exact mm|exact aa|exact sc|get images|get oo|get nn|exact copied0|exact ss].
Qed.
End ArithmeticFusedSymbolicRetainedGrades.
Print Assumptions ArithmeticFusedSymbolicRetainedGrades.through.
