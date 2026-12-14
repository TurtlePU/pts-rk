(** A single source width bounds both output codes at every pass site. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticEquality ArithmeticTermNodesBounds
 ArithmeticTermNodesSyntax ArithmeticTermNodesTotality ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortSeed
 ArithmeticWorkerBodySortCodeSyntax ArithmeticBoundedTermNodes ArithmeticExponentLaws ArithmeticAdditionCancellation
 ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews Workspace PassExistenceStep.
From ManuscriptPassSize Require PassSpace.
From ManuscriptFixedPass Require Export PassMeasures.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition seed_room p z:=And(Le(ArithmeticTermNodesBounds.limit z)(p 4))
 (Le(ArithmeticWorkerBodySortSupport.query(p 8)(p 8))(p 6)).
Lemma code G (p:env) z S tag d s h x y c n (threshold:p 8=PassSpace.payload z)
 (M:derives G(models p))(seed:derives G(old z S))(room:derives G(seed_room p z))
 (src:derives G(sc z S n(choose tag s h)))(P:derives G(pass(p 0)(p 1)d s h x y c))
 (dest:derives G(sc(p 2)(p 3)n(choose tag x y))):
 derives G(Le(choose tag x y)(PassSpace.ceiling z)).
Proof.
 pose (src_fit:=field _ _ _ _ _ 1 src).
 assert(seed_sort:derives G(ArithmeticWorkerBodySortSupport.fact(p 6)(p 7)(p 8)(choose tag s h))).
 { eapply(ArithmeticWorkerBodySortSeed.seed _ z S _ _ _ _ n);[exact seed|part M|part room| |exact src].
   eapply transitive;[exact src_fit|rewrite threshold;apply ArithmeticAdditionCancellation.extend_right]. }
 pose (counts:=ArithmeticTermNodesTotality.total G z S (p 4)(p 5)n (choose tag s h)
       seed ltac:(part M) (and_left _ _ _ room) src).
 eapply ex_elim;[exact counts|].
 match goal with |-derives (?F::?ctx) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(I:=here ctx F);pose(J:=F::ctx) end.
 pose proof(m _ M)as mm;rewrite models_ren in mm.
 pose proof(m _ P)as pp;rewrite pass_ren in pp.
 pose proof(m _ seed_sort)as ss;rewrite ArithmeticWorkerBodySortSupport.fact_rename,choose_ren in ss.
 assert(data:derives J (initial(map_env Datatypes.S p)(choose tag (shift_term s)(shift_term h))(Var 0))).
 { apply and_intro;[destruct tag;exact(and_right _ _ _ (and_right _ _ _ I))|exact ss]. }
 pose proof(PassMeasures.measured _ _ tag _ _ _ _ _ _ _ mm pp data) as res.
 pose proof(m _ dest)as out;rewrite sc_ren,choose_ren in out.
 unfold shift_formula;cbn [rename_formula];rewrite choose_ren,PassSpace.ceiling_ren.
 eapply (PassSpace.from_entry _ (shift_term(p 2))(shift_term(p 3))(shift_term(p 4))(shift_term(p 5))
        (shift_term(p 6))(shift_term(p 7))(shift_term z)(shift_term n));[|exact out| | |].
 - apply and_intro;[part mm|apply and_intro;part mm].
 - eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticExponentLaws.monotone;
     eapply transitive;[exact(and_left _ _ _ I)|exact(m _ src_fit)]|exact(and_left _ _ _ res)].
 - pose proof(and_right _ _ _ res)as kept;change (derives J (ArithmeticWorkerBodySortSupport.fact(shift_term(p 6))(shift_term(p 7))(shift_term(p 8))(choose tag(shift_term x)(shift_term y)))) in kept;rewrite threshold in kept;exact kept.
 - exact(m _ (field _ _ _ _ _ 0 src)).
Qed.
Print Assumptions code.
