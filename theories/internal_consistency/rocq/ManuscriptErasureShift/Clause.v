(** Open all needed raw shifts together. Child calls use the same receiver
    and decrease strictly on the old physical subject. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticSuccessorDeductions.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureShift Require Export Install VarTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma graph_ren W R k t u f:rename_formula f(graph W R k t u)=graph(rn f W)(rn f R)(rn f k)(rn f t)(rn f u).
Proof. unfold graph,ShiftFrame.raw;rewrite fact_rename;reflexivity. Qed.
Lemma joined G e s x k d u v (F:derives G(funded(flip e)))(I:derives G(past e d))(D:derives G(Eq(full s x)d))
 (B:regs_fit G(flip e)s x)(K:derives G(Le k(x 0)))(S:sites G((flip e)0)((flip e)3)(Succ((flip e)2))((flip e)1)s x)
 (L:derives G(graph((flip e)6)((flip e)7)k(full s x)u))(R:derives G(graph((flip e)6)((flip e)7)k(ErasureFunctionViews.raw s x)v))
 (nonvar:s<>evar):derives G(erases((flip e)10)((flip e)11)(Succ(x 0))u v).
Proof.
 eapply(collect _ _ _ _ (offers _ _ _ _ _ F K B S));intros J f m w h;rewrite erases_ren.
 pose proof(m _ F)as F1;rewrite funded_ren in F1.
 pose proof(m _ I)as I1;unfold past in I1;rewrite BoundedWalk.past_ren in I1.
 pose proof(m _ D)as D1;cbn [rename_formula]in D1;rewrite full_ren in D1.
 pose proof(m _ L)as L1;pose proof(m _ R)as R1;rewrite graph_ren,full_ren in L1;rewrite graph_ren,raw_ren in R1.
 eapply(Install.write J (mapped(rn f)(flip e))s(acted f x)(rn f k)(fun i=>w i 1) _ _ F1).
 - intros i lt;exact(m _ (B i lt)).
 - exact(m _ K).
 - intros i j hit;change(nth_error(jobs s(mapped(rn f)x)(rn f k))i=Some j)in hit;rewrite <-(jobs_ren s x k f),nth_error_map in hit;destruct(nth_error(jobs s x k)i)as[t|]eqn:entry;inversion hit;subst.
   assert(kind:mode t=Scoped).
   { destruct s;destruct i as [|[|[|[|[|[|i]]]]]];cbn[jobs nth_error]in entry;try discriminate;try(destruct i;discriminate);injection entry as <-;reflexivity. }
   destruct t as [b n d0 t y c];cbn [mode]in kind;subst b;exact(and_left _ _ _ (snd(h _ _ entry))).
 - exact(move_sites _ _ _ _ _ _ _ _ _ m S).
 - intros n t y cut l r lt;apply(prior _ (mapped(rn f)e) _ F1 I1 n t y cut l r (right_equality _ _ _ _ D1 lt)).
 - exact nonvar.
 - exact L1.
 - exact R1.
Qed.
