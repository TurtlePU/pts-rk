(** The physical six beta certificates of a five-field Church selector.
    No register of a projection scratch table occurs in this term. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From AgreementIntegration Require Import AgreementSelectorEvaluation AgreementChurchSelector AgreementSelectorBeta AgreementSelectorTails AgreementSelectorScope.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
From ManuscriptProjectionCost Require Import SelectorKey.
From ManuscriptProjectionCost Require Prices Projected.
From AgreementIntegration Require Import AgreementOpenAbstraction AgreementProductView AgreementProductSelectors.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptErasureLifting Require Donor Rebase.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticCallBounds ArithmeticPairDeductions ArithmeticLogicalDeductions ArithmeticAdditionCancellation.
Import ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac quote t:=lazymatch t with
 |Var ?i=>constr:(slot i)
 |ArithmeticTreeCodes.numeral ?i=>constr:(digit i)
 |nc ?i=>let c:=eval vm_compute in (StructuralCodes.encode_nat i) in
   let x:=eval cbv beta iota delta[literal ArithmeticTreeCodes.tag_number] in (literal c) in quote x
 |pair_term ?l ?r=>let a:=quote l in let b:=quote r in constr:(pair a b)
 end.

Local Ltac price_syntax x v z:=
 let t:=eval cbv beta iota zeta delta[selector idx sel dots dummy fresh sort ap var lam binary unary atom ArithmeticTreeCodes.tag_number] in x in
 let s:=quote t in apply(Prices.shell _ s v z);[vm_compute;lia|].
Lemma selector_bound G f z:derives G(Le(selector f)(it 32 z)).
Proof. destruct f;match goal with |-derives _ (Le ?s _) =>price_syntax s (fun _:nat=>Zero) z;intro;apply zero end. Qed.
Lemma fresh_bound G z:derives G(Le fresh(it 32 z)).
Proof. price_syntax constr:(AgreementOpenAbstraction.fresh) (fun _:nat=>Zero) z;intro;apply zero. Qed.
Lemma binder G t z (fee:derives G(Le t z)):derives G(Le(lam dummy t)(it 32 z)).
Proof. change(derives G(Le(lam dummy((fun _:nat=>t) 0))(it 32 z))).
 let x:=eval cbv beta iota zeta delta[dummy sort lam binary unary atom ArithmeticTreeCodes.tag_number] in (lam dummy(Var 0)) in
 let s:=quote x in apply(Prices.shell G s(fun _:nat=>t)z);[vm_compute;lia|intro;exact fee].
Qed.
Lemma erasure G V H W R n t y z (old:derives G(TypingProgram.model V R(Succ W)H))(raw:derives G(model W R(Succ W)))
 (C:derives G(erases V H n t y))(fee:derives G(Le t z)):derives G(Le y(it 24 z)).
Proof.
 eapply(Donor.aux G (Donor.width(Add n t)));intros J f mv P L dst six.
 pose proof(mv _ old)as o;rewrite model_ren in o;pose proof(mv _ raw)as r;rewrite model_rename in r.
 pose proof(mv _ C)as c;rewrite erases_ren in c.
 
 pose(width:=reflexive J(rename_term f(Donor.width(Add n t))));rewrite Donor.width_ren in width at 1.
 pose(a:=Donor.start _ _ _ _ _ _ _ _ _ _ _ _ r o dst six width(reflexive _ _)c).
 cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename.
 exact(transitive _ _ _ _ (Rebase.paid_bound _ _ _ _ (mv _ fee)(and_right _ _ _ a))(Prices.ceiling _ _ _ (reflexive _ _))).
Qed.
Local Ltac left_child:=eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
Local Ltac right_child:=eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound].
Local Ltac numeral_child:=apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Lemma parts G v i (member:In i [7;8;11;12]):derives G(Le(v i)(church v)).
Proof.
 destruct (Nat.eq_dec i 7)as [->|e7];[right_child;left_child;left_child;left_child;right_child;numeral_child|].
 destruct (Nat.eq_dec i 8)as [->|e8];[right_child;left_child;left_child;right_child;numeral_child|].
 destruct (Nat.eq_dec i 11)as [->|e11];[right_child;left_child;right_child;apply reflexive|].
 destruct (Nat.eq_dec i 12)as [->|e12];[right_child;right_child;apply reflexive|].
 exfalso;cbn in member;intuition congruence.
Qed.
Lemma input_parts G a b A B:
 (derives G(Le A(prod a b A B))*derives G(Le B(prod a b A B)))%type.
Proof. split;[left_child;right_child|right_child];apply reflexive. Qed.
Theorem physical G p n a b A B L v z (h:AgreementProjectedRows.supply G p)
 (P:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)
 (code:derives G(erases(p 0)(p 1)n(prod a b A B)L))(size:derives G(Le(prod a b A B)z)):
 Projected.fits G(it 56 z)v.
Proof.
 pose(short:=fun d t y (c:derives G(erases(p 0)(p 1)d t y))(b:derives G(Le t z))=>
 erasure _ _ _ _ _ _ _ _ _ (AgreementProjectedRows.source _ _ h)(AgreementProjectedRows.original _ _ h)c b).
 pose(full:=short _ _ _ code size);pose(piece:=input_parts G a b A B).
 pose(dom:=short _ _ _ (domain_row _ _ _ _ _ _ _ _ _ _ _ _ P)(transitive _ _ _ _ (fst piece)size)).
 pose(cod:=short _ _ _ (codomain_row _ _ _ _ _ _ _ _ _ _ _ _ P)(transitive _ _ _ _ (snd piece)size)).
 assert(visible:forall i,In i [7;8;11;12]->derives G(Le(v i)(it 56 z))).
 { intros i m;eapply transitive;[exact(parts G v i m)|].
   eapply transitive;[eapply left_equality;[exact(ArithmeticEquality.symmetry _ _ _ (whole _ _ _ _ _ _ _ _ _ _ _ _ P))|exact full]|apply ArithmeticTermTowerBounds.height_monotone;lia]. }
 intros [|[|[|[|[|[|i]]]]]].
 - exact(visible 7 ltac:(cbn;tauto)).
 - exact(visible 8 ltac:(cbn;tauto)).
 - exact(visible 11 ltac:(cbn;tauto)).
 - exact(visible 12 ltac:(cbn;tauto)).
 - exact(transitive _ _ _ _ dom(ArithmeticTermTowerBounds.height_monotone 24 56 ltac:(lia) G z)).
 - exact(binder _ _ _ cod).
 - destruct i;apply zero.
Qed.
Print Assumptions physical.
