(** Uniform congruence at the predecessor depth for an arbitrary signed
    proof, using bounded induction on the proof code in the source table. *)
From ManuscriptSourceSix Require Export BinderRows.
From AgreementIntegration Require Import AgreementSignedInduction AgreementApplicationBudget AgreementApplicationResult.
From AgreementIntegration Require AgreementApplication AgreementSignedCases.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticEquations Require Import EquationProgram.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassObservation ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality ArithmeticRelativeModelCarrier
 ArithmeticPositiveMonotonicity ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam).
Definition query (p:nat->term)n e s t:=Imp(row(p 0)(p 1)n e s t)(Imp(Eq n(Succ(p 8)))(output p e s t)).
Definition invariant:=query(fun i=>Var(4+i))(Var 1)(Var 0)(Var 2)(Var 3).
Lemma value p x:ArithmeticFusedSymbolicVectorClock.value 4 invariant p x=query p(x 1)(x 0)(x 2)(x 3).
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,invariant,query,output,AgreementApplicationResult.base,seed;
 cbn[subst_formula];rewrite row_sub,result_sub,priced_sub,!ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma small:bounded invariant.
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply bounded_ex,bounded_and;[constructor|apply fact_bounded]]]. Qed.
Lemma bank_value p:subst_formula p(receiver_bank Var)=receiver_bank p.
Proof. unfold receiver_bank,scope;cbn[subst_formula];rewrite bank_at,fact_subst;reflexivity. Qed.
Lemma bank_ren p f:rename_formula f(receiver_bank p)=receiver_bank(act f p).
Proof. unfold receiver_bank,scope;cbn[rename_formula];rewrite AgreementApplication.bank_ren,fact_rename;reflexivity. Qed.
Lemma output_ren p e s t f:rename_formula f(output p e s t)=output(act f p)(rn f e)(rn f s)(rn f t).
Proof. unfold output;rewrite result_ren,AgreementApplication.base_ren,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition opening G p e s t Z (P:derives G(output p e s t))
 (use:forall J f w,TypingViews.moves G J f->derives J(funded(AgreementApplicationResult.base(act f p))(rn f e)w)->
 derives J(row(act f p 4)(act f p 5)(act f p 8)w(lam(act f p 7)(rn f s))(lam(act f p 7)(rn f t)))->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply take;[exact P|]. intros J f w mv cost raw;apply(use J f w mv);
 [rewrite <-AgreementApplication.base_ren;exact cost|rewrite !ArithmeticBinaryConstructors.binary_rename in raw;exact raw]. Qed.
Lemma sym_case G p n e s t (M:derives G(receiver_bank p))(same:derives G(Eq n(Succ(p 8))))
 (old:derives G(row(p 0)(p 1)n e s t))(child:derives G(output p e s t)):derives G(output p(unary ESym e)t s).
Proof. eapply opening;[exact child|]. intros J f w mv cost row.
 rewrite output_ren,ArithmeticArgumentPruning.unary_rename. pose proof(mv _ M)as B;rewrite bank_ren in B.
 pose proof(mv _ old)as R;rewrite row_ren in R.
 exact(reverse_body _ _ _ _ _ _ _ (and_left _ _ _ B)(mv _ same) R cost row).
Qed.
Lemma trans_case G p n e d s u t (M:derives G(receiver_bank p))(same:derives G(Eq n(Succ(p 8))))
 (l:derives G(row(p 0)(p 1)n e s u))(r:derives G(row(p 0)(p 1)n d u t))
 (left:derives G(output p e s u))(right:derives G(output p d u t)):derives G(output p(binary ETrans e d)s t).
Proof.
 eapply opening;[exact left|]. intros J f w mv fw lw.
 pose proof(mv _ right)as second;rewrite output_ren in second.
 rewrite output_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ M)as B;rewrite bank_ren in B.
 pose proof(mv _ l)as l1;pose proof(mv _ r)as r1;rewrite row_ren in l1,r1.
 eapply opening;[exact second|]. intros K j v mo fv rv.
 rewrite output_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mo _ B)as bank2;rewrite bank_ren in bank2.
 pose proof(mo _ l1)as l2;pose proof(mo _ r1)as r2;rewrite row_ren in l2,r2.
 pose proof(mo _ fw)as cost;rewrite fund_ren,AgreementApplication.base_ren in cost.
 pose proof(mo _ lw)as first;rewrite row_ren,!ArithmeticBinaryConstructors.binary_rename in first.
 eapply join_body;[exact(and_left _ _ _ bank2)|exact(mo _ (mv _ same))|exact l2|exact r2|exact cost|exact fv|exact first|exact rv].
Qed.
Lemma handlers:handles invariant(receiver_bank Var).
Proof.
 intros G p a x k valid B F children raw ih;rewrite bank_value in B.
 pose(y:=AgreementSignedInduction.regs(fields k a)).
 eapply(ArithmeticFusedSymbolicVectorEquality.transport G 4 invariant p y x).
 { intros [|[|[|[|i]]]] h;try lia;first[exact(F 1)|exact(F 0)|exact(F 2)|exact(F 3)]. }
 rewrite value;unfold query;apply imp_intro,imp_intro.
 match goal with |-derives ?J _=>assert(mv:forall A,derives G A->derives J A)by(intros A h;do 2 apply under;exact h)end.
 pose(M:=mv _ B);pose(O:=fun i o ys H=>mv _ (raw i o ys H));pose(C:=fun i o ys H=>mv _ (children i o ys H)).
 destruct k;try solve[exfalso;cbn in valid;intuition discriminate];cbn[y AgreementSignedInduction.regs fields nth]in *.
 - eapply reflexive_body;[exact M|apply here|apply under,here|exact(O 0 _ _ eq_refl)].
 - eapply reduction_body;[exact M|apply here|exact(C 0 _ _ eq_refl)].
 - pose proof(mv _ (ih 0 _ eq_refl))as H;rewrite value in H. pose(c:=C 0 _ _ eq_refl).
   eapply sym_case;[exact M|apply here|exact c|exact(imp_elim _ _ _ (imp_elim _ _ _ H c)(here _ _))].
 - pose proof(mv _ (ih 0 _ eq_refl))as L;pose proof(mv _ (ih 1 _ eq_refl))as H;rewrite value in L,H.
   pose(l:=C 0 _ _ eq_refl);pose(r:=C 1 _ _ eq_refl).
   eapply trans_case;[exact M|apply here|exact l|exact r|exact(imp_elim _ _ _ (imp_elim _ _ _ L l)(here _ _))|
   exact(imp_elim _ _ _ (imp_elim _ _ _ H r)(here _ _))].
Qed.
Definition frame S H R W V K A n:=SignedRows.regs[S;H;R;Succ W;V;K;W;A;n].
Theorem lambda_body G S H R W V K A n e s t
 (old:derives G(TypingProgram.model S R(Succ W)H))(target:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(grow:derives G(Le S V))
 (original_room:derives G(Le(Workspace.price(Add S A))W))
 (room:derives G(Le(receiver(capacity(Workspace.price(Add S A)) S))V))
 (edge:derives G(row S H(Succ n)e s t))(annotation:derives G(scope R W n A)):
 derives G(result(Workspace.price(Add S A))V K n e(lam A s)(lam A t)).
Proof.
 pose(p:=frame S H R W V K A n);pose(x:=SignedRows.regs[e;Succ n;s;t]).
 assert(M:derives G(receiver_bank p)).
 { apply and_intro;[|exact annotation]. repeat apply and_intro;first[exact target|exact raw|apply eq_reflexivity|exact grow|
 exact original_room|exact room|eapply(ArithmeticRelativeModelCarrier.included_models G TypingProgram.program);[exact grow|apply reflexive|
 unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|exact old|exact target]]. }
 pose proof(signed_induction invariant(receiver_bank Var)small handlers G p x old ltac:(rewrite bank_value;exact M) edge)as proof.
 rewrite value in proof;exact(imp_elim _ _ _ (imp_elim _ _ _ proof edge)(eq_reflexivity _ _)).
Qed.
Print Assumptions small.
Print Assumptions lambda_body.
