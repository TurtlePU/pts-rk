(** Write the three-higher digit and the two genuine shifts read by erase_pi.
    Selection uses bounded existentials in the one receiving raw model. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticPolynomialShift
 ArithmeticPolynomialShiftSyntax ArithmeticPairSquaring ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptDeletionSeed Require Export SeedRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition num p i:=BEx(budget p)(fact(sh(p 5))(Succ(sh(p 4)))Natural[Var 0;plus3(sh i)]).
Definition edge p t:=BEx(budget p)(fact(sh(p 5))(Succ(sh(p 4)))Shift[Zero;sh t;Var 0]).
Lemma b_ren p f:rn f(budget p)=budget(mapped(rn f)p).
Proof. unfold budget,Workspace.price,base;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma num_ren p i f:rename_formula f(num p i)=num(mapped(rn f)p)(rn f i).
Proof. unfold num,BEx;cbn[rename_formula];rewrite fact_rename;cbn[map rn lift_rename];unfold plus3;
 cbn[rn];rewrite !ArithmeticFormulaActions.rename_shift,b_ren;reflexivity. Qed.
Lemma edge_ren p t f:rename_formula f(edge p t)=edge(mapped(rn f)p)(rn f t).
Proof. unfold edge,BEx;cbn[rename_formula];rewrite fact_rename;cbn[map rn lift_rename];rewrite !ArithmeticFormulaActions.rename_shift,b_ren;reflexivity. Qed.
Lemma digit G p i (F:derives G(funded p))(small:derives G(Le i(base p))):derives G(num p i).
Proof.
 pose(a:=fun _ : nat=>i).
 pose proof(Workspace.pay G(ArithmeticNumericEnvelopes.head_limit(plus3(Var 0)))a(base p)ltac:(vm_compute;lia)(fun _=>small))as fee.
 rewrite ArithmeticNumericEnvelopes.head_limit_subst in fee.
 pose(lim:=transitive _ _ _ _ fee(available _ _ 256 ltac:(lia) F)).
 eapply ex_elim;[exact(ArithmeticNaturalTotality.natural_total _ _ _ (plus3 i)(dst _ _ F)lim)|].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(h:=here J A)end.
 unfold shift_formula;rewrite num_ren;apply(ex_intro _ _ (Var 0));unfold num,inst;cbn[subst_formula];rewrite fact_subst;
 cbn[map plus3 subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[|exact(and_right _ _ _(and_right _ _ _ h))].
 pose proof(Workspace.pay G(Exp(ArithmeticNumericEnvelopes.ambient(plus3(Var 0))))a(base p)ltac:(vm_compute;lia)(fun _=>small))as hi.
 cbn[subst_term]in hi;rewrite ArithmeticNaturalTotality.ambient_subst in hi.
 pose proof(m _ hi)as H;match type of H with derives ?J _=>change(derives J (Le(rn S(Exp(ArithmeticNumericEnvelopes.ambient(plus3 i))))(rn S(budget p))))in H end.
 rewrite b_ren in H;eapply transitive;[exact(and_left _ _ _ h)|exact H].
Qed.
Lemma shift G p n t (F:derives G(funded p))(d:derives G(Le n(budget p)))(s:derives G(Le t(budget p)))
 (sq:derives G(Le(ArithmeticPairSquaring.square t)(budget p)))(sc:derives G(fact(p 5)(Succ(p 4))Scope[n;t])):derives G(edge p t).
Proof.
 pose(a:=fun i=>if Nat.eqb i 0 then n else t).
 pose proof(Workspace.pay G(ArithmeticPolynomialShiftSyntax.capacity(Var 0)(Var 1))a(budget p)
 ltac:(vm_compute;lia)ltac:(intros [|j];[exact d|exact s]))as fee.
 rewrite ArithmeticPolynomialShiftSyntax.capacity_subst in fee.
 pose(h:=ArithmeticPolynomialShift.construct G(p 4)(p 5)(p 4)(p 5)n Zero t (dst _ _ F)(dst _ _ F)
 (transitive _ _ _ _ fee(room _ _ F))(zero _ _)sc).
 eapply ex_elim;[exact h|];unfold shift_formula;rewrite edge_ren.
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(z:=here J A)end.
 apply(ex_intro _ _ (Var 0));unfold edge,inst;cbn[subst_formula];rewrite fact_subst;cbn[map subst_term replace_zero];
 rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[|exact(and_left _ _ _(and_right _ _ _ z))].
 pose proof(m _ sq)as H;cbn[rename_formula]in H;rewrite b_ren in H;exact(transitive _ _ _ _ (and_left _ _ _ z)H).
Qed.
(** Move the remaining physical premises across one existential elimination. *)
Ltac normalize_seed H:=
 try first[rewrite funded_ren in H|rewrite num_ren in H|rewrite edge_ren in H|rewrite made_ren in H|rewrite erases_ren in H|rewrite fact_rename in H];
 cbn[rename_formula] in H;
 repeat first[rewrite funded_ren in H|rewrite num_ren in H|rewrite edge_ren in H|rewrite made_ren in H|
 rewrite b_ren in H|rewrite erases_ren in H|rewrite fact_rename in H].
Ltac select_seed h bound row:=
 lazymatch type of h with derives ?G0 _ =>
 eapply ex_elim;[exact h|];clear h;
 lazymatch goal with |-derives (?A::?J) _ =>
 let m:=fresh "lift" in pose(m:=ArithmeticSourceModelWitnesses.under_binder G0 A);
 repeat match goal with | H:derives ?GH _ |- _ => unify GH G0;
 let H1:=fresh in pose proof(m _ H)as H1;clear H;rename H1 into H;normalize_seed H end;
 unfold shift_formula;rewrite made_ren;
 pose proof(and_left _ _ _(here J A))as bound;pose proof(and_right _ _ _(here J A))as row
 end end.
