(** The computed-head case of weakening. Both the shifted newly exposed
    lambda and the shifted argument are constructed from their actual scopes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticModelCarrier ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionShiftSyntax ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticSuperdevelopmentSubstitutionShiftNodes ArithmeticSuperdevelopmentSubstitutionShiftCapacity ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionShiftBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionShiftSyntax.ArithmeticSuperdevelopmentSubstitutionShiftSyntax ArithmeticSuperdevelopmentSubstitutionShiftModels.ArithmeticSuperdevelopmentSubstitutionShiftModels.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition raw (p:nat->term) u b y:=fact (p 2) (p 3) Substitute [Zero;u;b;y].
Lemma raw_rename p u b y f:rename_formula f (raw p u b y)=raw (ren f p) (rename_term f u) (rename_term f b) (rename_term f y).
Proof. apply fact_rename. Qed.
Record data G p n k f u a b v s x y:Type:=Data {
 frame:settings G p;cut:derives G (Le k n);source:derives G (sc p n (App f u));
 observed_parent:derives G (observed p n (App f u) s);
 head:derives G (observed p n f (Lam a b));arg:derives G (observed p n u v);contractum:derives G (raw p v b s);
 first:derives G (slide p k (App f u) x);second:derives G (slide p k s y);
 left:derives G (row p n f (Lam a b));right:derives G (row p n u v)}.
Arguments frame {G p n k f u a b v s x y} _.
Arguments source {G p n k f u a b v s x y} _.
Arguments cut {G p n k f u a b v s x y} _.
Arguments arg {G p n k f u a b v s x y} _.
Arguments head {G p n k f u a b v s x y} _.
Arguments first {G p n k f u a b v s x y} _.
Ltac carry m H:=ArithmeticSuperdevelopmentSubstitutionShiftNodes.send m H.
Definition lift G p n k f u a b v s x y K g (m:move G K g) (P:data G p n k f u a b v s x y):
 data K (ren g p) (rename_term g n) (rename_term g k) (rename_term g f) (rename_term g u) (rename_term g a) (rename_term g b) (rename_term g v) (rename_term g s) (rename_term g x) (rename_term g y).
Proof.
 destruct P as [F J S O H A D X Y L R];constructor;[exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.lift G p K g m (ren g p) (fun _=>eq_refl) F)|exact (m _ J)|carry m S|carry m O|carry m H|carry m A|pose proof (m _ D) as e;rewrite raw_rename in e;exact e|carry m X|carry m Y|carry m L|carry m R].
Defined.
Definition hscope G p n k f u a b v s x y (P:data G p n k f u a b v s x y):derives G (sc p n (Lam a b)).
Proof. eapply post;[exact (frame P)|exact (head P)|eapply and_left;exact (ArithmeticScopeViews.node_children _ AppNode _ _ n f u (scope_model (frame P)) (source P))]. Defined.
Definition ascope G p n k f u a b v s x y (P:data G p n k f u a b v s x y):derives G (sc p n v).
Proof. eapply post;[exact (frame P)|exact (arg P)|eapply and_right;exact (ArithmeticScopeViews.node_children _ AppNode _ _ n f u (scope_model (frame P)) (source P))]. Defined.
Definition assemble G p n k f u a b v s x y X Y U ann body
 (P:data G p n k f u a b v s x y) (e:derives G (Eq x (App X Y)))
 (sx:derives G (slide p k f X)) (sy:derives G (slide p k u Y)) (ht:derives G (slide p k (Lam a b) (Lam ann body))) (ss:derives G (slide p (Succ k) b body)) (su:derives G (slide p k v U)):derives G (target p (Succ n) x y).
Proof.
 pose proof (hscope _ _ _ _ _ _ _ _ _ _ _ _ P) as hs;pose proof (ascope _ _ _ _ _ _ _ _ _ _ _ _ P) as au.
 destruct P as [F J S O H A D SX SY L R].
 pose proof (ArithmeticScopeViews.node_children G AppNode (p 4) (p 5) n f u (scope_model F) S) as src.
 pose proof (ArithmeticScopeViews.node_children G LamNode (p 4) (p 5) n a b (scope_model F) hs) as dom.
 pose proof (use G p n f (Lam a b) k X (Lam ann body) L (and_left _ _ _ src) J sx ht) as lf.
 pose proof (use G p n u v k Y U R (and_right _ _ _ src) J sy su) as rt.
 eapply ArithmeticSuperdevelopmentSubstitutionShiftNodes.new_target;[apply symmetry;exact e|apply eq_reflexivity|].
 eapply (ArithmeticSuperdevelopment.beta G (p 10) (p 9) (Succ (p 8)) (p 11) (Succ n) X Y ann body U y);[exact (target_graph F)|exact lf|exact rt| |exact (head_bound G p n _ _ k _ _ F O (ArithmeticSuperdevelopmentSubstitutionShiftNodes.new_slide G p k _ _ _ e SX) SY)].
 eapply (ArithmeticSuperdevelopmentSubstitutionShiftCapacity.square G (p 6) (p 7) (p 8) (p 9) n k v U b s y body);[exact (shift_model F)|exact (raw_model F)|exact (raw_room F)| | | |exact SY|exact su|exact ss].
 - eapply ArithmeticModelCarrier.original_fact;[exact (scope_to_shift G p F)|exact (scope_model F)|exact (shift_model F)|exact au].
 - eapply ArithmeticModelCarrier.original_fact;[exact (scope_to_shift G p F)|exact (scope_model F)|exact (shift_model F)|exact (and_right _ _ _ dom)].
 - pose proof (external_model G p F) as o;unfold raw in D;rewrite (width G p F) in o,D.
   eapply ArithmeticModelCarrier.original_fact;[exact (external_to_shift G p F)|exact o|exact (shift_model F)|exact D].
Defined.
Definition lambda G p n k f u a b v s x y X Y ht U (P:data G p n k f u a b v s x y) (e:derives G (Eq x (App X Y)))
 (sx:derives G (slide p k f X)) (sy:derives G (slide p k u Y)) (sh:derives G (slide p k (Lam a b) ht)) (su:derives G (slide p k v U)):derives G (target p (Succ n) x y).
Proof.
 eapply (node_view G p LamNode k a b ht);[exact (frame P)|exact sh|];intros K g m ann body h sa sb;rewrite ArithmeticSuperdevelopmentSubstitutionShiftNodes.target_rename;cbn [rename_term].
 eapply (assemble K (ren g p) (rename_term g n) (rename_term g k) (rename_term g f) (rename_term g u));[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ m P)|carry m e|carry m sx|carry m sy|eapply ArithmeticSuperdevelopmentSubstitutionShiftNodes.new_slide;[exact h|carry m sh]|exact sb|carry m su].
Defined.
Definition argument G p n k f u a b v s x y X Y ht (P:data G p n k f u a b v s x y) (e:derives G (Eq x (App X Y)))
 (sx:derives G (slide p k f X)) (sy:derives G (slide p k u Y)) (sh:derives G (slide p k (Lam a b) ht)):derives G (target p (Succ n) x y).
Proof.
 eapply (choose G p n k v);[exact (frame P)|exact (cut P)|exact (ascope _ _ _ _ _ _ _ _ _ _ _ _ P)|];intros K g m U su;rewrite ArithmeticSuperdevelopmentSubstitutionShiftNodes.target_rename;cbn [rename_term].
 eapply (lambda K (ren g p) (rename_term g n) (rename_term g k) (rename_term g f) (rename_term g u));[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ m P)|carry m e|carry m sx|carry m sy|carry m sh|exact su].
Defined.
Definition function G p n k f u a b v s x y X Y (P:data G p n k f u a b v s x y) (e:derives G (Eq x (App X Y)))
 (sx:derives G (slide p k f X)) (sy:derives G (slide p k u Y)):derives G (target p (Succ n) x y).
Proof.
 eapply (choose G p n k (Lam a b));[exact (frame P)|exact (cut P)|exact (hscope _ _ _ _ _ _ _ _ _ _ _ _ P)|];intros K g m ht sh;rewrite ArithmeticSuperdevelopmentSubstitutionShiftNodes.target_rename;cbn [rename_term];rewrite binary_rename in sh.
 eapply (argument K (ren g p) (rename_term g n) (rename_term g k) (rename_term g f) (rename_term g u));[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ m P)|carry m e|carry m sx|carry m sy|exact sh].
Defined.
Definition complete G p n k f u a b v s x y (P:data G p n k f u a b v s x y):derives G (target p (Succ n) x y).
Proof.
 eapply (node_view G p AppNode k f u x);[exact (frame P)|exact (first P)|];intros K g m X Y e sx sy;rewrite ArithmeticSuperdevelopmentSubstitutionShiftNodes.target_rename;cbn [rename_term].
 eapply (function K (ren g p) (rename_term g n) (rename_term g k) (rename_term g f) (rename_term g u));[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ m P)|exact e|exact sx|exact sy].
Defined.
End ArithmeticSuperdevelopmentSubstitutionShiftBeta.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionShiftBeta.complete.
