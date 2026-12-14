(** Construct both outer replacements in the raw classifier square.
    The input supplies only the saved codomain shift, the original
    application's substitution and the scopes of its three inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRankedOccurrenceInduction ArithmeticDomainSyntax ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticSubstitutionScope ArithmeticExistingRawSubstitution
 ArithmeticRawSubstitutionModelSyntax ArithmeticSubstitutionInterchangeConstruction ArithmeticFusedSymbolicClassifierSquare
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicClassifierCopies.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs := (nat -> term).
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R op xs := (fact R (Succ W) op xs).
Local Abbreviation mod W R := (model W R (Succ W)).
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cut := ArithmeticScopeCarrier.scope_limit.
Local Abbreviation cap := ArithmeticFusedSymbolicClassifierSquare.cap.
Local Abbreviation target := ArithmeticRawSubstitutionModelSyntax.target.
Local Abbreviation res := ArithmeticSubstitutionInterchangeConstruction.result.
Local Abbreviation fresh := ArithmeticFusedSymbolicClassifierSquare.fresh.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=constr:(and_right _ _ _ H) in get q].
Definition base (p:fs) := And (raw (p 0)(p 1) Scope [Succ(Succ(p 6));p 8])
 (And (raw (p 0)(p 1) Scope [Succ(p 6);p 9])
 (And (raw (p 0)(p 1) Scope [p 6;p 10])
 (And (raw (p 0)(p 1) Shift [Succ Zero;p 7;p 8])
      (raw (p 0)(p 1) Substitute [Zero;p 9;p 8;p 11])))).
Lemma base_ren p f:rename_formula f (base p)=base (ren f p).
Proof. unfold base;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition fill (p:fs) V T x y i:=match i with 0=>V|1=>T|13=>x|14=>y|_=>p i end.
Definition enlarged W:=Add W (target W).
Definition bound W:=enlarged (cut W).
Lemma enlarged_ren W f:rn f (enlarged W)=enlarged(rn f W).
Proof. unfold enlarged;cbn [rename_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_rename;reflexivity. Qed.
Lemma bound_ren W f:rn f (bound W)=bound(rn f W).
Proof. unfold bound;rewrite enlarged_ren,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition copy (p:fs) W T x y:=And (raw W T Substitute [Zero;p 10;p 9;x])
 (And (raw W T Substitute [Zero;p 10;p 11;y])(res (cap W) Zero x (p 7) y)).
Definition output G p W F:=forall K f T x y,ext G K f->derives K (mod (rn f W) T)->
 derives K (copy (ren f p)(rn f W) T x y)->derives K (rename_formula f F).
Definition move_output G p W F J f (mv:ext G J f)(go:output G p W F):output J (ren f p)(rn f W)(rename_formula f F).
Proof.
 intros K g T x y mg mm data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (f0:=fun i=>g(f i)).
 eapply (go K f0 T x y);
 [exact (ArithmeticRankedOccurrenceInduction.compose G J K f g mv mg)|
  unfold f0;rewrite <-(rename_term_comp W g f);exact mm|].
 unfold copy,ren,f0 in data|-*;cbn beta in data|-*;rewrite !rename_term_comp in data;exact data.
Defined.
Definition choose G W R n t v F (Y:derives G (ArithmeticExistingRawSubstitution.result W R n v t))
 (go:forall K f x,ext G K f->derives K (raw(rn f W)(rn f R) Substitute [rn f n;rn f v;rn f t;x])->derives K (rename_formula f F)):derives G F.
Proof.
 eapply ex_elim;[exact Y|].
 match goal with |-derives (?A::?J) _=>exact (go (A::J) S (Var 0)(ArithmeticSourceModelWitnesses.under_binder G A)(and_right _ _ _ (here J A))) end.
Defined.
Definition at_outputs G p V T x y (M:derives G (mod(p 0)(p 1)))(MT:derives G (mod V T))
 (I:derives G (Le (p 0) V))(src:derives G (base p))
 (arg:derives G (raw V T Substitute [Zero;p 10;p 9;x]))(out:derives G (raw V T Substitute [Zero;p 10;p 11;y])):
 derives G (copy p V T x y).
Proof.
 pose (lift:=fun op args=>ArithmeticModelCarrier.original_fact G (p 0) V (p 1) T op args I M MT).
 apply and_intro;[exact arg|apply and_intro;[exact out|]].
 eapply (ArithmeticFusedSymbolicClassifierSquare.construct G (fill p V T x y));[exact MT|].
 repeat first [exact arg|exact out|apply lift;get src|apply and_intro].
Qed.
Definition at_model G p T Z (M:derives G (mod(p 0)(p 1)))(MT:derives G (mod(enlarged(p 0)) T))
 (src:derives G (base p))(sc:derives G (raw (p 0)(p 1) Scope [Succ(p 6);p 11]))
 (go:output G p (enlarged(p 0)) Z):derives G Z.
Proof.
 pose (V:=enlarged(p 0)).
 pose (make:=fun t (s:derives G (raw(p 0)(p 1) Scope [Succ(p 6);t]))=>
   ArithmeticExistingRawSubstitution.construct G (p 0)(p 1) V T (p 6) Zero (p 10)t M MT
    (ArithmeticDigitBounds.extend_left _ _ _) ltac:(get src) s (zero _ _)).
 pose (arg:=make (p 9) ltac:(get src)). pose (out:=make (p 11) sc).
 eapply (choose G V T Zero (p 9)(p 10) Z arg);intros J f x mv ax.
 pose proof (mv _ out) as out0;rewrite ArithmeticExistingRawSubstitution.result_rename in out0.
 eapply (choose J (rn f V)(rn f T) Zero (rn f(p 11))(rn f(p 10)) _ out0);intros K g y mg sy.
 pose (pass:=move_output G p V Z J f mv go).
 eapply (pass K g (rn g (rn f T))(rn g x) y mg).
 - pose proof (mg _ (mv _ MT)) as mm;rewrite !model_rename in mm;exact mm.
 - pose (P:=ren g (ren f p)). pose proof (mg _ (mv _ M)) as mm;rewrite !model_rename in mm.
   pose proof (mg _ (mv _ MT)) as mt;rewrite !model_rename in mt.
   pose proof (mg _ (mv _ src)) as cc;rewrite !base_ren in cc.
   pose proof (mg _ ax) as xx;rewrite fact_rename in xx.
   eapply at_outputs;[exact mm|exact mt|exact (mg _ (mv _ (ArithmeticAdditionCancellation.extend_right G (p 0)(target(p 0)))))|
   exact cc|exact xx|exact sy].
Qed.
Definition copied G p T Z (M:derives G (mod(p 0)(p 1)))(MT:derives G (mod(cut(p 0)) T))
 (src:derives G (base p))(go:output G p (bound(p 0)) Z):derives G Z.
Proof.
 pose (V:=cut(p 0)). pose (q:=fill p V T Zero Zero).
 pose (lift:=fun op args=>ArithmeticScopeCarrier.lift_fact G (p 0) V (p 1) T op args (reflexive _ _) M MT).
 assert (cc:derives G (base q)) by (repeat first [apply lift;get src|apply and_intro]).
 pose (sc:=ArithmeticSubstitutionScope.scope_substitute G (p 0) V (p 1) T (Succ(p 6)) Zero (p 9)(p 8)(p 11)
   (reflexive _ _) M MT (zero _ _) ltac:(get src) ltac:(apply lift;get src) ltac:(get src)).
 eapply (fresh G (enlarged V));intros J f Y mv my.
 pose proof (mv _ MT) as mm;rewrite model_rename in mm.
 pose proof (mv _ cc) as c0;rewrite base_ren in c0.
 pose proof (mv _ sc) as s0;rewrite fact_rename in s0;rewrite enlarged_ren in my.
 eapply (at_model J (ren f q) Y _ mm my c0 s0).
 intros K g S0 x y mg m0 d0.
 eapply (move_output G p (bound(p 0)) Z J f mv go K g S0 x y mg);
 unfold bound;rewrite enlarged_ren;assumption.
Qed.
Theorem construct G p F (M:derives G (mod (p 0)(p 1)))(src:derives G (base p))
 (go:output G p (bound(p 0)) F):derives G F.
Proof.
 eapply (fresh G (cut(p 0)));intros J f T mv mt.
 pose proof (mv _ M) as mm;rewrite model_rename in mm.
 pose proof (mv _ src) as c0;rewrite base_ren in c0;rewrite ArithmeticScopeCarrier.scope_limit_rename in mt.
 eapply (copied J (ren f p) T _ mm mt c0).
 pose (pass:=move_output G p (bound(p 0)) F J f mv go).
 rewrite bound_ren in pass;exact pass.
Qed.
End ArithmeticFusedSymbolicClassifierCopies.
Print Assumptions ArithmeticFusedSymbolicClassifierCopies.construct.
