(** A changed child may ask for any subject observation at a strictly smaller
    incoming witness, in an arbitrary selector and environment. *)
From Stdlib Require Import List Lia.
From ObserverContextWalk Require Export Survey.
From ManuscriptCostedContext Require Scratch PaidContext.
From ManuscriptObserverWindow Require AcceptedWindow.
From ObserverExpansion Require Rows.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma input_ren e b a E t q d p k f:rename_formula f (input e b a E t q d p k)=input (act f e) b (rn f a)(rn f E)(rn f t)(rn f q)(rn f d)(rn f p)(rn f k).
Proof. apply BoundedPair.accepted_ren. Qed.
Lemma result_ren e b a E t q p k f:rename_formula f (result e b a E t q p k)=result (act f e) b (rn f a)(rn f E)(rn f t)(rn f q)(rn f p)(rn f k).
Proof. apply BoundedPair.result_ren. Qed.
Lemma step_ren e n c x y f:rename_formula f(step e n c x y)=step(act f e)(rn f n)(rn f c)(rn f x)(rn f y).
Proof. apply fact_rename. Qed.
Lemma choose_ren dir x y f:rn f(incoming dir x y)=incoming dir(rn f x)(rn f y).
Proof. destruct dir;reflexivity. Qed.
Lemma history_ren e dir d f:rename_formula f(history e dir d)=history(act f e)dir(rn f d).
Proof. apply past_ren. Qed.
Ltac normalize:=repeat first[rewrite ArithmeticCallSyntax.pair_rename|rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename|rewrite choose_ren].
Ltac normalize_in h:=repeat first[rewrite ArithmeticCallSyntax.pair_rename in h|rewrite ArithmeticBinaryConstructors.binary_rename in h|rewrite ArithmeticArgumentPruning.unary_rename in h|rewrite choose_ren in h].
Ltac carry mv h:=let w:=fresh in pose proof (mv _ h) as w;
 rewrite ?premises_ren,?input_ren,?step_ren,?result_ren,?history_ren,?fact_rename in w;
 cbn [rename_formula rename_term map] in w;normalize_in w;clear h;rename w into h.
Ltac goal_result:=rewrite result_ren;normalize.
Lemma old_fit G e:derives G (Le (e 5) (external e)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma step_fit G e:derives G (Le (e 1) (external e)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Qed.
Lemma copy_room G e (M:derives G(premises e)):derives G (Le (e 5) (e 9)).
Proof. eapply transitive;[apply (Scratch.syntax_fits G (external e) (e 13)),old_fit|take M]. Qed.
Definition changes G e d b s t:=forall J f a E q w p k,mv G J f->derives J (Le (Succ w) (rn f d))->
 derives J (input (act f e) b a E (rn f s) q w p k)->derives J (Le k (rn f (e 13)))->
 derives J (result (act f e) b a E (rn f t) q p k).
Lemma descendant G e d b rev n c x y (M:derives G(premises e)) (H:derives G(history e rev d)) (S:derives G(step e n c x y)):
 changes G e d b (incoming rev x y) (incoming rev y x).
Proof. intros J f a E q w p k move lt I cap;rewrite choose_ren in I |- *;carry move M;carry move H;carry move S;
 eapply recurse;[take M|exact H|exact lt|exact S|exact I|exact cap]. Qed.
Lemma unchanged G e d b s (M:derives G(premises e)):changes G e d b s s.
Proof. intros J f a E q w p k move lt I cap;carry move M;eapply (Scratch.unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w);
 [take M|take M|take M|apply copy_room,M|exact cap|exact I]. Qed.
Lemma compose_move G J K f g (F:mv G J f)(L:mv J K g):mv G K (fun i=>g(f i)).
Proof. intros A H;pose proof (L _ (F _ H)) as w;rewrite ArithmeticDomainSyntax.rename_formula_comp in w;exact w. Qed.
Lemma lift_change G J f e d b s t (F:mv G J f) (C:changes G e d b s t):
 changes J (act f e) (rn f d) b (rn f s) (rn f t).
Proof. intros K g a E q w p k move lt I cap;pose proof (C K (fun i=>g(f i)) a E q w p k (compose_move _ _ _ _ _ F move)) as use.
 unfold result,input,act in *;rewrite !rename_term_comp in *;apply use;assumption. Qed.
Lemma apply_here G e d b s t a E q w p k (C:changes G e d b s t) (lt:derives G(Le(Succ w)d))
 (I:derives G(input e b a E s q w p k))(cap:derives G(Le k(e 13))):derives G(result e b a E t q p k).
Proof. pose (idn:=fun i:nat=>i).
 assert (move:mv G G idn) by (intros F h;unfold idn;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
 pose proof (C G idn a E q w p k move) as use;unfold input,result,act,idn in use;rewrite !ArithmeticClauseRenaming.term_identity in use;exact (use lt I cap).
Qed.
Lemma cast_result G e b a E t q p k u r v j (T:derives G(Eq t u))(Q:derives G(Eq q r))(P:derives G(Eq p v))(K:derives G(Eq k j))
 (A:derives G(result e b a E t q p k)):derives G(result e b a E u r v j).
Proof.
 pose (rr:=fun t q p k=>result e b a E t q p k).
 let recover H body := lazymatch type of H with derives _ (Eq ?l ?r)=>let v:=fresh in pose proof (eq_subst G l r body) as v;unfold inst in v;rewrite !BoundedPair.result_sub,!instantiate_shift_term in v;eapply v;[exact H|] end in
 unfold result in *;
 recover K (BoundedPair.result (shift_term(e 9))(shift_term(e 10))(shift_term(e 11))(shift_term(e 12)) b (shift_term a)(shift_term E)(shift_term u)(shift_term r)(shift_term v)(Var 0));
 recover P (BoundedPair.result (shift_term(e 9))(shift_term(e 10))(shift_term(e 11))(shift_term(e 12)) b (shift_term a)(shift_term E)(shift_term u)(shift_term r)(Var 0)(shift_term k));
 recover Q (BoundedPair.result (shift_term(e 9))(shift_term(e 10))(shift_term(e 11))(shift_term(e 12)) b (shift_term a)(shift_term E)(shift_term u)(Var 0)(shift_term p)(shift_term k));
 recover T (BoundedPair.result (shift_term(e 9))(shift_term(e 10))(shift_term(e 11))(shift_term(e 12)) b (shift_term a)(shift_term E)(Var 0)(shift_term q)(shift_term p)(shift_term k));exact A.
Qed.
Lemma source_term G e b a E s t q d p k (X:derives G (Eq s t)) (I:derives G(input e b a E s q d p k)):derives G (input e b a E t q d p k).
Proof. apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ I)];repeat split;first[exact X|apply eq_reflexivity|exact tt]|exact (and_right _ _ _ I)]. Qed.
Print Assumptions descendant.
