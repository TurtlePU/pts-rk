(** Open the concrete compact map on each list and advance on their two
    actual tails, retaining the head values from those very maps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticEnvironmentShiftView
 ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedIndexedNestedLiftSyntax ArithmeticFusedIndexedNestedSetup.
Module ArithmeticFusedIndexedNestedPairs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Module S:=ArithmeticFusedIndexedNestedLiftSyntax.ArithmeticFusedIndexedNestedLiftSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation rel:=A.related.
Local Abbreviation map P E F:=(M.envshift (A.core P) E F).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sh P a v:=(ArithmeticCheckerFacts.fact (M.syntax_table (A.core P)) (Succ (M.syntax_bound (A.core P))) Shift [Zero;a;v]).
Definition peel G P E a X B (m:derives G (A.conditions P)) (s:derives G (map P (ext E a) X))
 (step:forall H f,move G H f->forall E0 v,
  derives H (Eq (rn f X) (ext E0 v))->derives H (map (A.rename_parameters f P) (rn f E) E0)->
  derives H (sh (A.rename_parameters f P) (rn f a) v)->derives H (rename_formula f B)):derives G B.
Proof.
 pose (c:=A.width P).
 pose (v:=ArithmeticEnvironmentShiftView.node_view G c _ _ _ E a X (M.worker_model G _ (and_left _ _ _ m)) s).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact v]. unfold raise.
 match goal with |-derives (?p::?K) _=>pose (h:=here K p);eapply (step _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 c G p) (Var 1) (Var 0)) end;
 [exact (and_left _ _ _ h)|exact (and_left _ _ _ (and_right _ _ _ h))|do 2 eapply and_right;exact h].
Defined.
Lemma ren_comp P f g:A.rename_parameters g (A.rename_parameters f P)=A.rename_parameters (fun i=>g(f i)) P.
Proof. unfold A.rename_parameters;rewrite A.action_comp;apply A.action_ext;intro t;apply ArithmeticEquality.rename_term_comp. Qed.
Definition pair G P E a F b X Z B (m:derives G (A.conditions P)) (left:derives G (map P (ext E a) X))
 (right:derives G (map P (ext F b) Z))
 (step:forall H f,move G H f->forall E0 x F0 y,
  derives H (Eq (rn f X) (ext E0 x))->derives H (map (A.rename_parameters f P) (rn f E) E0)->
  derives H (sh (A.rename_parameters f P) (rn f a) x)->
  derives H (Eq (rn f Z) (ext F0 y))->derives H (map (A.rename_parameters f P) (rn f F) F0)->
  derives H (sh (A.rename_parameters f P) (rn f b) y)->derives H (rename_formula f B)):derives G B.
Proof.
 eapply (peel G P E a X B m left);intros H f mv E0 x ex mx sx.
 pose proof (mv _ m) as mm;rewrite A.cond_ren in mm.
 pose proof (mv _ right) as rr;rewrite M.envshift_rename,ArithmeticBinaryConstructors.binary_rename in rr.
 eapply (peel H (A.rename_parameters f P) (rn f F) (rn f b) (rn f Z) _ mm rr);intros J g mv0 F0 y ey my sy.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (step J (fun i=>g(f i)) ltac:(intros Y d;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (mv0 _ (mv _ d)))
  (rn g E0) (rn g x) F0 y).
 - pose proof (mv0 _ ex) as h;cbn [rename_formula] in h;rewrite ArithmeticEquality.rename_term_comp,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof (mv0 _ mx) as h;rewrite M.envshift_rename,ArithmeticEquality.rename_term_comp in h;rewrite <-ren_comp;exact h.
 - pose proof (mv0 _ sx) as h;rewrite ArithmeticCheckerFacts.fact_rename in h;cbn [List.map rename_term] in h;rewrite ArithmeticEquality.rename_term_comp in h;rewrite <-ren_comp;exact h.
 - rewrite <-ArithmeticEquality.rename_term_comp;exact ey.
 - rewrite <-ArithmeticEquality.rename_term_comp,<-ren_comp;exact my.
 - rewrite <-ArithmeticEquality.rename_term_comp,<-ren_comp;exact sy.
Defined.
Definition node G P j w v E a F b X Z (m:derives G (A.conditions P)) (cut:derives G (Le (Succ j) (A.width P)))
 (arg:derives G (M.shifted (A.core P) Zero w v)) (old:derives G (S.at_code P E)) (before:derives G (rel P j w E F))
 (left:derives G (map P (ext E a) X)) (right:derives G (map P (ext F b) Z))
 (head:forall H f,move G H f->forall D x Q y,
  derives H (Le (ext D x) (A.width (A.rename_parameters f P)))->derives H (Le (ext Q y) (A.width (A.rename_parameters f P)))->
  derives H (rel (A.rename_parameters f P) (Succ (rn f j)) (rn f v) D Q)->
  derives H (sh (A.rename_parameters f P) (rn f a) x)->derives H (sh (A.rename_parameters f P) (rn f b) y)->
  derives H (rel (A.rename_parameters f P) (Succ (rn f j)) (rn f v) (ext D x) (ext Q y))):
 derives G (rel P (Succ j) v X Z).
Proof.
 eapply pair;[exact m|exact left|exact right|];intros H f mv D x Q y ex mx sx ey my sy.
 rewrite A.rel_ren;cbn [rename_term].
 pose proof (mv _ old) as oo;rewrite S.at_rename in oo.
 pose proof (mv _ before) as rr;rewrite A.rel_ren in rr.
 pose proof (mv _ arg) as aa;rewrite M.shifted_rename in aa.
 pose proof (mv _ cut) as jj.
 pose proof (mv _ (ArithmeticEnvironmentMapOperations.env_field G _ _ _ 1 left)) as lx.
 pose proof (mv _ (ArithmeticEnvironmentMapOperations.env_field G _ _ _ 1 right)) as ly.
 assert (tail:derives H (rel (A.rename_parameters f P) (Succ (rn f j)) (rn f v) D Q)).
 { eapply (S.use_at H (A.rename_parameters f P) (rn f E) (rn f j) (rn f w) (rn f F) D Q (rn f v));
 [exact oo|apply and_intro;[exact jj|apply and_intro;[exact rr|apply and_intro;[exact mx|apply and_intro;[exact my|exact aa]]]]]. }
 eapply ArithmeticFactTransport.transport;[|exact (head H f mv D x Q y (left_equality _ _ _ _ ex lx) (left_equality _ _ _ _ ey ly) tail sx sy)].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ex|split;[apply symmetry;exact ey|exact tt]]]].
Defined.
End ArithmeticFusedIndexedNestedPairs.
Print Assumptions ArithmeticFusedIndexedNestedPairs.node.
