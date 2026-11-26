(** A true product query on a lambda is exactly its literal ranked
    interface. The original source query is used on neutral subjects.
    This interpretation answers the unary lambda question at every
    physical stamp and context on which it is asked. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyNodes ArithmeticFusedOccurrenceCopyActivePrices ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyCanonicalQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation self:=ArithmeticFusedOccurrenceCopyMotive.answers.
Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation back:=ArithmeticFusedOccurrenceCopyNodes.backward.
Definition query Q p d n t l i j:=Or(And(Eq d Zero)(read(pars p)n t l i j))(And(test Q p d n t l i j)(Imp(Eq d Zero)(Not(shape true t)))).
Definition motive Q:=ArithmeticRankedOccurrenceInduction.Motive(query Q)
 (fun p d n t l i j=>ltac:(unfold query;repeat first[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply ArithmeticFusedOccurrenceCopyInterface.reading_bounded|solve [apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_eq]|apply bounded_or|apply bounded_and|apply bounded_imp|apply bounded_eq|apply bounded_bot]))
 (fun p q d n t l i j E=>ltac:(unfold query;rewrite(ArithmeticRankedOccurrenceInduction.test_ext Q p q _ _ _ _ _ _ E);f_equal;f_equal;apply ArithmeticFusedOccurrenceCopyInterface.reading_ext;intros [|[|[|h]]];unfold pars,rank;repeat rewrite E;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query,Not;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren,ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticFusedOccurrenceCopyHead.shape_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query,Not;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyInterface.reading_sub,ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticFusedOccurrenceCopyHead.shape_sub;reflexivity)).
Definition at_lambda G Q p n t l i j(R:derives G(read(pars p)n t l i j)):derives G(key(motive Q)true p n t l i j).
Proof. apply or_left,and_intro;[apply eq_reflexivity|exact R]. Defined.
Definition at_neutral G Q p n t l i j(R:derives G(key Q true p n t l i j))(H:derives G(Not(shape true t))):derives G(key(motive Q)true p n t l i j).
Proof. apply or_right,and_intro;[exact R|apply imp_intro,under;exact H]. Defined.
Definition read_lambda G Q p n t l i j(R:derives G(key(motive Q)true p n t l i j))(H:derives G(shape true t)):derives G(read(pars p)n t l i j).
Proof. eapply or_elim;[exact R|eapply and_right;apply here|apply false_elim;eapply imp_elim;[eapply imp_elim;[eapply and_right;apply here|apply eq_reflexivity]|apply under;exact H]]. Defined.
Theorem response G Q p n t l:derives G(self(motive Q)p n t l t l).
Proof. apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros K f i j mv I J ask;apply imp_intro;eapply read_lambda;[apply under;exact ask|apply here]. Qed.
Definition write_at G p n A t cv dom al bl cap ag ah bg bh i j
 (room:derives G(Le cv(rank p)))(ann:derives G(ent(pars p)cap n A al ag ah))(body:derives G(ent(pars p)cap(Succ n)t bl bg bh))
 (E:derives G(Eq dom i))(H:derives G(Eq bg j)):derives G(read(pars p)n(lam A t)(bind cv dom al bl)i j).
Proof.
 pose(s:=fun k=>nth k[A;t;cv;al;bl;cap;bh]Zero);pose (ax:=fun k=>ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ k ann);pose (bx:=fun k=>ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ k body).
 eapply(ArithmeticFusedOccurrenceCopyInterface.pack G(pars p)n(lam A t)(bind cv dom al bl)i j s 0).
 - intros k b;do 7(destruct k as [|k];[first[exact(ax 2)|exact(bx 2)|exact room|exact(ax 3)|exact(bx 3)|exact(ax 0)|exact(bx 5)]|]);lia.
 - eapply (ArithmeticFusedOccurrenceCopyInterface.change G(pars p)n(lam A t)(bind cv dom al bl)dom bg i j s 0 E H);apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact body]].
Defined.
Theorem backward G Q p n A t cv dom al bl cap ag ah bg bh m B u CV DOM cl zl d BG BH
 (M:derives G(model(pars p)))(room:derives G(Le cv(rank p)))(ann:derives G(ent(pars p)cap n A al ag ah))(old:derives G(ent(pars p)cap(Succ n)t bl bg bh))
 (new:derives G(ent(pars p)d(Succ m)u zl BG BH))(I:derives G(Eq dom DOM))(J:derives G(Eq bg BG)):
 back G(motive Q)p n(lam A t)(bind cv dom al bl)m(lam B u)(bind CV DOM cl zl).
Proof.
 intros K f i j mv bi bj ask;rewrite !ArithmeticBinaryConstructors.binary_rename in *;unfold bind in ask|-*;rewrite !ArithmeticCallSyntax.pair_rename in ask|-*.
 pose(pf:=ren f p);pose proof(mv _ room)as bounds;cbn [rename_formula] in bounds;rewrite ArithmeticUniformStampObservers.rank_ren in bounds.
 pose proof(mv _ ann)as a;pose proof(mv _ old)as o;pose proof(mv _ new)as u0.
 unfold ent in a,o,u0;cbn [pars] in a,o,u0;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren in a,o,u0.
 pose proof(mv _ M)as mm;unfold model in mm;cbn [pars] in mm;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in mm.
 pose (actual:=read_lambda K Q pf(rn f m)(lam(rn f B)(rn f u))(bind(rn f CV)(rn f DOM)(rn f cl)(rn f zl))i j ask (ArithmeticFusedOccurrenceCopyHead.shape_at K true _ _ _ (eq_reflexivity K _))).
 pose (values:=ArithmeticFusedOccurrenceCopyActivePrices.pair K(pars pf)(rn f m)(rn f B)(rn f u)(rn f CV)(rn f DOM)(rn f cl)(rn f zl)i j(rn f d)(rn f BG)(rn f BH)mm actual u0).
 apply at_lambda;eapply write_at;[exact bounds|exact a|exact o|eapply transitivity;[exact(mv _ I)|apply symmetry;eapply and_left;exact values]|eapply transitivity;[exact(mv _ J)|apply symmetry;eapply and_right;exact values]].
Qed.
End ArithmeticFusedOccurrenceCopyCanonicalQuery.
Print Assumptions ArithmeticFusedOccurrenceCopyCanonicalQuery.backward.
Print Assumptions ArithmeticFusedOccurrenceCopyCanonicalQuery.response.
