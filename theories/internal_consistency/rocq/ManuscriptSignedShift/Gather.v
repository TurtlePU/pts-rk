(** Open independent raw and recursive tickets in a single EA context. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptSignedShift Require Export Tickets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition found G a f (js:list job)(v:nat->env):=forall i j,nth_error js i=Some j->
 ((forall l,l<3->derives G(Le(v i l)(rn f(a 6))))*derives G(point(mapped(rn f)a)(act(rn f)j)(v i)))%type.
Lemma flatten G a j w f g:derives G(point(mapped(rn g)(mapped(rn f)a))(act(rn g)(act(rn f)j))w)->
 derives G(point(mapped(rn(fun i=>g(f i)))a)(act(rn(fun i=>g(f i)))j)w).
Proof. destruct j as [[| |] n d s t k];unfold point,mapped,act;cbn[mode depth key left right cut];
 rewrite !ArithmeticEquality.rename_term_comp;trivial. Qed.
Theorem collect js:forall G a Z,(forall i j,nth_error js i=Some j->derives G(ticket a j))->
 (forall J f,TypingViews.moves G J f->forall v,found J a f js v->derives J(rename_formula f Z))->derives G Z.
Proof.
 induction js as [|j tail ih];intros G a Z avail go.
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z).
   assert(idmove:TypingViews.moves G G (fun i=>i))by(intros F h;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
   apply(go G _ idmove(fun _ _=>Zero));intros [|i] q bad;discriminate.
 - eapply(ih G a Z);[intros i q h;exact(avail(S i)q h)|]. intros J f m v have.
   pose proof(m _ (avail 0 j eq_refl))as one;rewrite ticket_ren in one.
   eapply(use _ _ _ _ one);intros K g next w b p;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply(go K (fun i=>g(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m next)
     (fun i=>match i with 0=>w|S i=>mapped(rn g)(v i) end)).
   intros [|i] q eq;cbn [nth_error] in eq.
   + inversion eq;subst;split;[intros l lt;pose proof(b l lt)as h;unfold mapped in h;rewrite ArithmeticEquality.rename_term_comp in h;exact h|apply flatten;exact p].
   + split;[intros l lt;pose proof(next _ (fst(have i q eq)l lt))as h;cbn [rename_formula] in h;rewrite ArithmeticEquality.rename_term_comp in h;exact h|].
     pose proof(next _ (snd(have i q eq)))as h;rewrite point_ren in h;apply flatten;exact h.
Qed.
Print Assumptions collect.
