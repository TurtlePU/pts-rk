(** Uniform zero-rank decoration of the physical term in any original
    Scope row. Both the table and its output are bounded in the original
    width. The traversal uses no source typing or formation evidence. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceCoherence Require Export UntaggedRows.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticPairDeductions ArithmeticDomainSyntax ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality UntaggedRows.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition frame (e:env):=And(model(e 0)(e 1)(Succ(e 0)))(Untagged.table(width(e 0))(e 2)).
Definition task (e:env) t n:=Imp(sc(e 0)(e 1)n t)(result(e 0)(e 2)t).
Definition schema (_:bool):=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma frame_sub e s:subst_formula s(frame e)=frame(fun i=>st s(e i)).
Proof. unfold frame;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,Untagged.model_sub,width_sub;reflexivity. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(act f e).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,frame_sub;unfold frame;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma task_at e t b v:instance 1 schema b e t v=task e t(v 0).
Proof. unfold instance,schema,task,sc;cbn [subst_formula];rewrite fact_subst,result_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,task;apply bounded_imp;[apply fact_bounded|apply bounded_ex,bounded_and;[apply fact_bounded|constructor]]. Qed.
Lemma past_term G e t n s (h:derives G(past(both 1 schema)e t))
 (lt:derives G(Le(Succ s)t))(source:derives G(sc(e 0)(e 1)n s)):derives G(result(e 0)(e 2)s).
Proof. pose proof(BoundedWalk.child G 1 schema true e t s (fun _=>n) h lt
 (fun _ _=>Payment.within _ _ _ _ _ 0 source))as I;rewrite task_at in I;exact(imp_elim _ _ _ I source). Qed.
Lemma retarget G W H x y (eq:derives G(Eq x y))(p:derives G(result W H x)):derives G(result W H y).
Proof. pose proof(eq_subst G x y (result(shift_term W)(shift_term H)(Var 0)))as use.
 unfold inst in use;rewrite !result_sub,!instantiate_shift_term in use;exact(use eq p). Qed.
Lemma children G W H k x y (branch:In k[pi;DegreeProgram.lambda;app])(frame:derives G(Untagged.table(width W)H))
 (old:derives G(Le(form k x y)W))(L:derives G(result W H x))(R:derives G(result W H y)):
 derives G(result W H(form k x y)).
Proof.
 eapply(view _ _ _ _ _ L);intros J f move u left.
 pose proof(move _ R)as right;rewrite result_ren in right.
 eapply(view _ _ _ _ _ right);intros K g more v right'.
 pose proof(more _ left)as l;rewrite ready_ren,!rename_term_comp in l.
 rewrite ArithmeticDomainSyntax.rename_formula_comp,result_ren,form_ren.
 assert(m:mv G K (fun i=>g(f i)))by(intros A d;pose proof(more _ (move _ d))as D;now rewrite ArithmeticDomainSyntax.rename_formula_comp in D).
 eapply(UntaggedRows.join _ _ _ k _ _ (rn g u) v branch).
 - pose proof(m _ frame)as F;rewrite <-ArithmeticDomainSyntax.variables_substitution,Untagged.model_sub,width_sub,
    !ArithmeticSubstitutionComposition.term_variables in F;exact F.
 - pose proof(m _ old)as F;cbn [rename_formula] in F;rewrite form_ren in F;exact F.
 - exact l.
 - rewrite !rename_term_comp in right';exact right'.
Qed.
Lemma point G e t b (F:derives G(subst_formula e(frame Var)))(P:derives G(past(both 1 schema)e t)):
 derives G(instance 1 schema b e t Var).
Proof.
 rewrite frame_sub in F;rewrite task_at;apply imp_intro.
 match goal with |-derives (?A::G) _=>pose(s:=here G A);pose(m:=under _ A _ F);pose(p:=under _ A _ P)end.
 eapply(RawViews.open_scope _ _ _ _ _ _ (and_left _ _ _ m) s);intros J f move k x y key details.
 pose proof(move _ m)as model;rewrite frame_ren in model.
 pose proof(move _ p)as I;rewrite past_ren in I.
 pose proof(move _ s)as scope;rewrite sc_ren in scope.
 rewrite result_ren;eapply(retarget _ _ _ _ _ key).
 assert(B:derives J(Le(form k x y)(rn f(e 0))))by(eapply left_equality;[apply symmetry;exact key|exact(Payment.within _ _ _ _ _ 1 scope)]).
 destruct k;[apply leaf;[cbn;auto|exact(and_right _ _ _ model)|exact B]
            |apply leaf;[cbn;auto|exact(and_right _ _ _ model)|exact B]| | |].
 all:eapply children;[cbn;auto|exact(and_right _ _ _ model)|exact B| |].
 all:eapply (past_term _ (act f e) _ _ _ I);[eapply right_equality;[exact key|];
   eapply transitive with (t:=ArithmeticTreeCodes.pair_term x y);[first[apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]|
     apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]|
   first[exact(and_left _ _ _ details)|exact(and_right _ _ _ details)]].
Qed.
Theorem from_scope G W R H n t (raw:derives G(model W R(Succ W)))
 (tab:derives G(Untagged.table(width W)H))(input:derives G(sc W R n t)):derives G(result W H t).
Proof.
 pose(e:=fun i=>nth i[W;R;H]Zero).
 assert(F:derives G(subst_formula e(frame Var)))by(rewrite frame_sub;apply and_intro;assumption).
 pose proof(all_elim _ _ t (BoundedWalk.all 1 schema(frame Var)small point G e F))as P;rewrite prop_inst in P.
 pose proof(BoundedWalk.read G 1 schema true e t(fun _=>n)P(fun _ _=>Payment.within _ _ _ _ _ 0 input))as D;
 rewrite task_at in D;exact(imp_elim _ _ _ D input).
Qed.
Print Assumptions from_scope.
