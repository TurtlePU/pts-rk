(** Independently construct the two prefix observers and the two workers
    before using the zero-rank theorem. Their finite table witnesses share
    the same arithmetic scope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticHereditaryNormalSetup
 ArithmeticTypedModelSyntax ArithmeticTypingOffsetSetup ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftActions ArithmeticFusedOffsetObserver
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroModelChoice.
Module ArithmeticFusedZeroModelGroup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Inductive request:=working (W:term)|prefix (C h W D:term).
Definition renamed f r:=match r with working W=>working (rename_term f W)|prefix C h W D=>prefix (rename_term f C) (rename_term f h) (rename_term f W) (rename_term f D) end.
Lemma composed f g r:renamed g (renamed f r)=renamed (fun i=>g (f i)) r.
Proof. destruct r;unfold renamed;rewrite !rename_term_comp;reflexivity. Qed.
Definition allowed r:=match r with working _=>Eq Zero Zero|prefix C _ _ _=>Le ArithmeticFusedOffsetObserver.floor C end.
Lemma allowed_ren f r:rename_formula f (allowed r)=allowed (renamed f r).
Proof. destruct r;reflexivity. Qed.
Definition off C h W D (a:nat->term):=ArithmeticSupportedLiftNumerics.selected C (a 0) (a 1) h W D (fun i=>a (2+i)).
Definition obs C h W D a:=ArithmeticFusedOffsetObserver.observer (off C h W D a) (a 26) (a 27).
Definition point r (a:nat->term):=match r with
 | working W=>let B:=ArithmeticTypedModelSyntax.storage W in And (ArithmeticTypedModelSyntax.point W (a 0) (a 1) (a 2) (a 3))
 (And (Le (a 0) B) (And (Le (a 1) B) (And (Le (a 2) B) (Le (a 3) B))))
 | prefix C h W D=>And (ArithmeticTypingOffsetSetup.conditions (off C h W D a)) (conditions (obs C h W D a)) end.
Lemma point_ren r a f:rename_formula f (point r a)=point (renamed f r) (fun i=>rename_term f (a i)).
Proof. destruct r;unfold point,renamed,obs,off;cbn [rename_formula];[rewrite ArithmeticTypedModelSyntax.point_rename,ArithmeticTypedModelSyntax.storage_rename|
 rewrite ArithmeticTypingOffsetSetup.conditions_rename,conditions_rename,ArithmeticFusedOffsetObserver.observer_rename,ArithmeticSupportedLiftActions.selected_rename];reflexivity. Qed.
Definition offset_fields R N (q:nat->term) U I i:=match i with 0=>R|1=>N|26=>U|27=>I|Datatypes.S (Datatypes.S j)=>q j end.
Definition one G r X (F:derives G (allowed r))
 (step:forall K f,move G K f->forall a,derives K (point (renamed f r) a)->derives K (rename_formula f X)):derives G X.
Proof.
 destruct r as [W|C h W D].
 - eapply (ArithmeticFusedZeroModelChoice.typed G W);intros K f mv R N T I M B.
   apply (step K f mv (fun j=>match j with 0=>R|1=>N|2=>T|_=>I end)).
   apply and_intro;[exact M|];repeat apply and_intro;rewrite <-ArithmeticTypedModelSyntax.storage_rename;apply B;cbn [In];auto.
 - eapply (ArithmeticFusedZeroModelChoice.offset G C h W D);intros K f mv R N q P.
   pose (O:=ArithmeticSupportedLiftNumerics.selected (rename_term f C) R N (rename_term f h) (rename_term f W) (rename_term f D) q).
   apply (ArithmeticFusedZeroModelChoice.observer K O _ P);[exact (mv _ F)|].
   intros J g w U I A;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply (step J (fun i=>g (f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ mv w)
    (offset_fields (rename_term g R) (rename_term g N) (fun i=>rename_term g (q i)) U I)).
   pose proof (w _ P) as PP;rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticSupportedLiftActions.selected_rename,!rename_term_comp in PP.
   unfold O in A;rewrite ArithmeticSupportedLiftActions.selected_rename,!rename_term_comp in A.
   apply and_intro;[exact PP|exact A].
Defined.
Definition id_move G:move G G (fun i=>i).
Proof. intros Y HY;rewrite ArithmeticInductionSyntax.rename_identity;exact HY. Defined.
Definition empty G X (step:forall K f,move G K f->forall a:nat->nat->term,
 (forall i r,nth_error [] i=Some r->derives K (point (renamed f r) (a i)))->derives K (rename_formula f X)):derives G X.
Proof. rewrite <-(ArithmeticInductionSyntax.rename_identity X);apply (step G (fun i=>i) (id_move G) (fun _ _=>Zero)).
 intros [|i] r H;discriminate. Defined.
Definition group (fuel:nat):forall rs (short:length rs<=fuel) G X
 (funded:forall i r,nth_error rs i=Some r->derives G (allowed r))
 (step:forall K f,move G K f->forall a:nat->nat->term,
 (forall i r,nth_error rs i=Some r->derives K (point (renamed f r) (a i)))->derives K (rename_formula f X)),derives G X.
Proof.
 induction fuel as [|l IH];intros rs short G X funded step;destruct rs as [|r rs].
 - exact (empty G X step).
 - exfalso;cbn in short;lia.
 - exact (empty G X step).
 - apply (one G r X (funded 0 r eq_refl));intros K f mv a H.
 apply (IH (map (renamed f) rs));[rewrite length_map;cbn in short;lia| |].
   + intros i q HQ;rewrite nth_error_map in HQ.
   destruct (nth_error rs i) as [s|] eqn:E;[cbn in HQ;inversion HQ;subst q|discriminate].
   rewrite <-allowed_ren;apply mv;exact (funded (Datatypes.S i) s E).
   + intros J g w b Z;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply (step J (fun i=>g (f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ mv w)
    (fun i=>match i with 0=>fun j=>rename_term g (a j)|Datatypes.S u=>b u end)).
   intros [|i] q HQ;cbn [nth_error] in HQ.
     * inversion HQ;subst;pose proof (w _ H) as T;rewrite point_ren,composed in T;exact T.
     * rewrite <-composed;apply (Z i);rewrite nth_error_map,HQ;reflexivity.
Defined.
End ArithmeticFusedZeroModelGroup.
Print Assumptions ArithmeticFusedZeroModelGroup.group.
