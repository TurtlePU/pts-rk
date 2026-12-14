(** A shifted lambda at the head of an operator receives the same
    two grades from its original head. The target rank and the actual
    offset determine its original shape and re-register the reading. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftSupply ArithmeticOffsetShiftProgram ArithmeticOffsetGradeRecovery
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyShiftOrigin
 ArithmeticFusedSelectedOffsetReading ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyShiftReconstruction
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyShiftEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation rm:=ArithmeticCheckerFacts.model. Local Abbreviation om:=ArithmeticOffsetShiftProgram.model.
Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation lam:=(binary TLam).
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation table:=ArithmeticFusedSelectedOffsetReading.table.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Definition old_head G p O Y U d n t l g h k a u A b (M:derives G(model p))(D:derives G(ent p d n t l g h))(N:derives G(om O Y(Succ O)U(Succ O)))
 (L:derives G(off U(Succ O)k a t u))(E:derives G(Eq u(lam A b))):derives G(shape true t).
Proof.
 assert(s:derives G(off U(Succ O)k a t(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact L];repeat first[split|exact tt|apply eq_reflexivity|exact E]).
 eapply(ArithmeticFusedOccurrenceCopyShiftOrigin.at_node G p O Y U d n t l g h k a ArithmeticBinaryConstructors.LamNode A b _ M D N s).
 intros K f old z mv s0 en et el kids lx rx;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et.
Defined.
Theorem transfer G p W R O Y U n t l i j k a m u d g h A b
 (M:derives G(model p))(N:derives G(rm W R(Succ W)))(C:derives G(om O Y(Succ O)U(Succ O)))
 (L:derives G(off U(Succ O)k a t u))(D:derives G(ent p d m u l g h))(sc:derives G(raw R(Succ W)Scope[m;u]))
 (E:derives G(Eq u(lam A b)))(Q:derives G(read p n t l i j)):derives G(read p m u l i j).
Proof.
 eapply ex_elim;[exact(ArithmeticRankedRedexProgram.exists_model G(size(p 0)W)R(Succ W))|].
 match goal with |-derives (?B::?K) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G B);pose(J:=B::K)end.
 unfold shift_formula;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(P:=ren S p);pose(w:=shift_term W);pose(r:=shift_term R);pose(fresh:=table(P 0)w r(Var 0)).
 assert(check:derives J(model fresh))by(change(derives J(ArithmeticRankedRedexProgram.model(size(rn S(p 0))(rn S W))(rn S R)(Succ(rn S W))(Var 0)));rewrite <-ArithmeticRankStampShiftSupply.size_rename;eapply and_right;apply here).
 pose(mm:=ArithmeticRankedOccurrenceInduction.lift_model G p J S mv M).
 pose proof(mv _ Q)as q;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in q.
 pose proof(mv _ L)as s;rewrite ArithmeticOffsetShiftProgram.fact_rename in s.
 pose proof(mv _ D)as d0;unfold ent in d0;rewrite ArithmeticRankedRedexProgram.fact_rename in d0.
 pose proof(mv _ sc)as sc0;rewrite ArithmeticCheckerFacts.fact_rename in sc0.
 pose proof(mv _ C)as c0;rewrite ArithmeticOffsetShiftProgram.model_rename in c0.
 pose proof(mv _ N)as n0;rewrite ArithmeticCheckerFacts.model_rename in n0.
 pose proof(mv _ E)as e;cbn [rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose(r0:=ArithmeticFusedSelectedOffsetReading.observed J P w r(Var 0)(rn S O)(rn S U)(rn S Y)(rn S n)(rn S t)(rn S l)(rn S i)(rn S j)(rn S k)(rn S a)(rn S m)(rn S u)mm check n0 c0 q s sc0).
 eapply ArithmeticFusedSelectedOffsetReading.register_row;[exact check|exact mm|exact r0|exact d0|exact e].
Qed.
Theorem answer G Q p W R O Y U n t l i j k a m u d g h cap fg fh
 (M:derives G(model(pars p)))(N:derives G(rm W R(Succ W)))(C:derives G(om O Y(Succ O)U(Succ O)))
 (L:derives G(off U(Succ O)k a t u))(src:derives G(ent(pars p)cap n t l fg fh))(D:derives G(ent(pars p)d m u l g h))(sc:derives G(raw R(Succ W)Scope[m;u]))
 (E:derives G(shape true u))(q:derives G(key(motive Q)true p n t l i j)):derives G(key(motive Q)true p m u l i j).
Proof.
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;unfold shape in E;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact E].
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren;set(f:=fun h=>2+h).
 match goal with |-derives (?B::?K) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_block 2 G u B);pose(J:=B::K)end.
 pose proof(mv _ L)as off0;rewrite ArithmeticOffsetShiftProgram.fact_rename in off0.
 pose proof(mv _ src)as s0;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in s0.
 pose proof(mv _ D)as d0;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in d0.
 pose proof(mv _ sc)as sc0;rewrite ArithmeticCheckerFacts.fact_rename in sc0.
 pose proof(mv _ C)as c0;rewrite ArithmeticOffsetShiftProgram.model_rename in c0.
 pose proof(mv _ N)as n0;rewrite ArithmeticCheckerFacts.model_rename in n0.
 pose proof(mv _ M)as mm;unfold model,pars in mm;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in mm.
 pose proof(mv _ q)as ask;unfold key in ask;rewrite ArithmeticRankedOccurrenceInduction.test_rename in ask.
 pose(P:=ren f p);assert(ee:derives J(Eq(rn f u)(lam(Var 1)(Var 0))))by apply here.
 pose(was:=old_head J(pars P)(rn f O)(rn f Y)(rn f U)(rn f cap)(rn f n)(rn f t)(rn f l)(rn f fg)(rn f fh)(rn f k)(rn f a)(rn f u)(Var 1)(Var 0)mm s0 c0 off0 ee).
 assert(ans:derives J(read(pars P)(rn f m)(rn f u)(rn f l)(rn f i)(rn f j)))by(eapply transfer;[exact mm|exact n0|exact c0|exact off0|exact d0|exact sc0|exact ee|eapply ArithmeticFusedOccurrenceCopyCanonicalQuery.read_lambda;[exact ask|exact was]]).
 rewrite(ArithmeticFusedOccurrenceCopyInterface.reading_ext _ (pars P) _ _ _ _ _);[exact ans|intros[|[|[|v]]];first[apply ArithmeticUniformStampObservers.rank_ren|reflexivity]].
Qed.
End ArithmeticFusedOccurrenceCopyShiftEndpoint.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftEndpoint.answer.
