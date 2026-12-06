(** A single receiver, fixed before opening the signed source row, stores
    application congruence for every symbolic equality certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticFormulaActions ArithmeticParallelPassObservation ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality
 ArithmeticTermTowerBounds ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity.
From ManuscriptArithmeticEquations Require Import EquationProgram.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require Import AgreementSignedInduction AgreementApplicationBudget AgreementApplicationResult AgreementApplicationStorage AgreementSelectorStep.
From AgreementIntegration Require AgreementSignedCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rn:=rename_term.
Lemma bank_ren p f:rename_formula f(bank p)=bank(act f p).
Proof. rewrite <-(bank_at p),ArithmeticFormulaActions.rename_subst_formula;apply bank_at. Qed.
Lemma base_ren p f:rn f(base p)=base(act f p).
Proof. unfold base,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma query_ren op p n e s t f:rename_formula f(query op p n e s t)=query op(act f p)(rn f n)(rn f e)(rn f s)(rn f t).
Proof. unfold query;rewrite result_ren,base_ren,!app_ren;reflexivity. Qed.
Definition open_query G op p n e s t Z (P:derives G(query op p n e s t))
 (go:forall J f w,TypingViews.moves G J f->derives J(funded(base(act f p))(rn f e)w)->
 derives J(row(act f p 4)(act f p 5)(rn f n)w(applied op(rn f s)(act f p 7))(applied op(rn f t)(act f p 7)))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply take;[exact P|];intros J f w mv F R;apply(go J f w mv).
 - rewrite <-base_ren;exact F.
 - rewrite <-!app_ren in * || idtac;unfold act in *;rewrite !app_ren in R;exact R.
Qed.
Definition symmetry_case G op p n e s t (M:derives G(bank p))(old:derives G(row(p 0)(p 1)n e s t))
 (ih:derives G(query op p n e s t)):derives G(query op p n(unary ESym e)t s).
Proof.
 eapply(open_query _ _ _ _ _ _ _ _ ih);intros J f w mv F P.
 rewrite query_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof(mv _ M)as m;rewrite bank_ren in m;pose proof(mv _ old)as c;rewrite row_ren in c.
 exact(close_sym _ _ _ _ _ _ _ _ m c F P).
Qed.
Definition transitivity_case G op p n e d s m t (M:derives G(bank p))
 (l:derives G(row(p 0)(p 1)n e s m))(r:derives G(row(p 0)(p 1)n d m t))
 (il:derives G(query op p n e s m))(ir:derives G(query op p n d m t)):derives G(query op p n(binary ETrans e d)s t).
Proof.
 eapply(open_query _ _ _ _ _ _ _ _ il);intros J f w mv F P.
 pose proof(mv _ ir)as ir';rewrite query_ren in ir'.
 rewrite query_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ M)as bank1;rewrite bank_ren in bank1.
 pose proof(mv _ l)as l1;pose proof(mv _ r)as r1;rewrite row_ren in l1,r1.
 eapply(open_query _ _ _ _ _ _ _ _ ir');intros K g u mg U R.
 rewrite query_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mg _ bank1)as bank2;rewrite bank_ren in bank2.
 pose proof(mg _ l1)as l2;pose proof(mg _ r1)as r2;rewrite row_ren in l2,r2.
 pose proof(mg _ F)as fw;rewrite fund_ren,base_ren in fw.
 pose proof(mg _ P)as pw;rewrite row_ren,!app_ren in pw.
 exact(close_trans _ _ _ _ _ _ _ _ _ _ _ bank2 l2 r2 fw U pw R).
Qed.
Theorem handlers op:handles(invariant op)(bank Var).
Proof.
 intros G p a x k valid B F children raw ih.
 rewrite bank_at in B.
 pose(y:=regs(fields k a)).
 eapply (ArithmeticFusedSymbolicVectorEquality.transport G 4 (invariant op) p y x).
 { intros [|[|[|[|i]]]] h;try lia;first[exact(F 1)|exact(F 0)|exact(F 2)|exact(F 3)]. }
 rewrite at_point;unfold point;apply imp_intro,imp_intro.
 match goal with |-derives ?J _=>assert(mv:forall A,derives G A->derives J A)by(intros A h;do 2 apply under;exact h)end.
 pose (M:=mv _ B);pose (O:=fun i o ys H=>mv _ (raw i o ys H));pose(C:=fun i o ys H=>mv _ (children i o ys H)).
 destruct k;try solve [exfalso;cbn in valid;intuition discriminate];cbn [y regs fields nth] in *.
 - exact(close_refl _ _ _ _ _ M (under _ _ _ (here _ _)) (O 0 _ _ eq_refl)(here _ _)).
 - exact(close_reduce _ _ _ _ _ _ _ M (C 0 _ _ eq_refl)(here _ _)).
 - pose proof(mv _ (ih 0 _ eq_refl))as q;rewrite at_point in q.
   pose(c:=C 0 _ _ eq_refl).
   eapply symmetry_case;[exact M|exact c|].
   exact(imp_elim _ _ _ (imp_elim _ _ _ q c)(here _ _)).
 - pose proof(mv _ (ih 0 _ eq_refl))as L;pose proof(mv _ (ih 1 _ eq_refl))as R;rewrite at_point in L,R.
   pose(l:=C 0 _ _ eq_refl);pose(r:=C 1 _ _ eq_refl).
   eapply transitivity_case;[exact M|exact l|exact r| |];
   first[exact(imp_elim _ _ _ (imp_elim _ _ _ L l)(here _ _))|exact(imp_elim _ _ _ (imp_elim _ _ _ R r)(here _ _))].
Qed.
Definition frame S H R W V K side i:=nth i [S;H;R;Succ W;V;K;W;side] Zero.
Theorem congruence G op S H R W V K side n e s t
 (old:derives G(TypingProgram.model S R(Succ W)H))(target:derives G(TypingProgram.model V R(Succ W)K))
 (raw:derives G(model W R(Succ W)))(le:derives G(Le S V))
 (original_room:derives G(Le(Workspace.price(Add S side))W))
 (room:derives G(Le(receiver(capacity(Workspace.price(Add S side)) S))V))
 (edge:derives G(row S H n e s t))(sc:derives G(scope R W n side)):
 derives G(result(Workspace.price(Add S side)) V K n e(applied op s side)(applied op t side)).
Proof.
 pose(p:=frame S H R W V K side);pose(x:=fun i=>nth i [e;n;s;t] Zero).
 assert(C:derives G(bank p)).
 { repeat apply and_intro;first[exact target|exact raw|apply eq_reflexivity|exact le|exact original_room|exact room|
 eapply(ArithmeticRelativeModelCarrier.included_models G TypingProgram.program);[exact le|apply reflexive|
 unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|exact old|exact target]]. }
 pose proof(signed_induction (invariant op)(bank Var)(point_bounded op)(handlers op) G p x old
 ltac:(rewrite bank_at;exact C) edge)as d.
 rewrite at_point in d;exact(imp_elim _ _ _ (imp_elim _ _ _ d edge) sc).
Qed.
Print Assumptions congruence.
