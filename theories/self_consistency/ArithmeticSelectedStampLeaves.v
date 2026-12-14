(** The sort has no variable occurrences. At a variable, decide its index
    against the chosen declaration and recover the actual grade on a hit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFormulaActions ArithmeticFactTransport ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankStampRequest ArithmeticRankStampChildren ArithmeticRankedRedexProgram ArithmeticNormalConstructors ArithmeticArgumentPruning
 ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors ArithmeticSelectedDeclarations
 ArithmeticSelectedStampCases ArithmeticSelectedStampWitness ArithmeticSelectedDeclarationTransport.
Module ArithmeticSelectedStampLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankStampRequest.ArithmeticRankStampRequest ArithmeticSelectedStampStorage.ArithmeticSelectedStampStorage ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term.
Local Abbreviation fwidth X:=(ArithmeticRankStampWitness.width (obs X)).
Local Abbreviation cap X:=(ArithmeticRankStampWitness.carrier (obs X)).
Local Abbreviation raw:=ArithmeticRankStampWitness.payload.
Local Abbreviation bd:=ArithmeticRankStampNodes.capacity.
Local Abbreviation get:=ArithmeticRankStampNodes.used.
Definition ready X:=And (conditions (obs X)) (And (ArithmeticRankStampWitness.graph (obs X) (ranks X))
 (And (graphs (obs X) (selections X) (binders X)) (ArithmeticSelectedDeclarationTransport.frame (prefixes X) (obs X)))).
Lemma ready_ren X f:rename_formula f (ready X)=ready (ren f X).
Proof. unfold ready;cbn [rename_formula];rewrite conditions_rename,ArithmeticRankStampWitness.graph_ren,graphs_ren,ArithmeticSelectedDeclarationTransport.frame_ren;reflexivity. Qed.
Definition locals (n k a x y l r g b Z:term) (i:nat):=match i with 0=>n|1=>k|2=>a|3=>x|4=>y|5=>l|6=>r|7=>g|8=>b|_=>Z end.
Definition locals_bound G P n k a x y l r g b Z
 (N:derives G (Le n (ArithmeticRankStampWitness.carrier P))) (K:derives G (Le k (ArithmeticRankStampWitness.carrier P))) (A:derives G (Le a (ArithmeticRankStampWitness.carrier P)))
 (X:derives G (Le x (ArithmeticRankStampWitness.carrier P))) (Y:derives G (Le y (ArithmeticRankStampWitness.carrier P)))
 (L:derives G (Le l (ArithmeticRankStampWitness.carrier P))) (R:derives G (Le r (ArithmeticRankStampWitness.carrier P)))
 (S:derives G (Le g (ArithmeticRankStampWitness.carrier P))) (B:derives G (Le b (ArithmeticRankStampWitness.carrier P))):
 forall i,i<9->derives G (Le (locals n k a x y l r g b Z i) (ArithmeticRankStampWitness.carrier P)).
Proof. intros i I;do 9 (destruct i as [|i];[first [exact N|exact K|exact A|exact X|exact Y|exact L|exact R|exact S|exact B]|]);lia. Defined.
Ltac component H:=first [exact H|let a:=fresh in pose proof (and_left _ _ _ H) as a;exact a|let b:=fresh in pose proof (and_right _ _ _ H) as b;component b].
Definition leaf_bound G X v n c g k a i
 (B:derives G (raw (obs X) (ranks X) n (unary (ArithmeticNormalConstructors.leaf_tag v) c) (ArithmeticRankedRedexProgram.stamp_leaf v g) (ArithmeticRankedRedexProgram.stamp_leaf v g) Zero))
 (K:derives G (Le k (fwidth X))) (A:derives G (Le a (fwidth X))) (I:derives G (Le i (fwidth X))) (BG:derives G (Le g (fwidth X))):
 forall j,j<9->derives G (Le (locals n k a c i Zero Zero g Zero (ranks X) j) (cap X)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ B)) as e;apply locals_bound;first [exact (get _ _ _ _ _ _ _ _ 1 e)|apply bd;assumption|apply zero|idtac].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact (get _ _ _ _ _ _ _ _ 2 e)].
Defined.
Definition guarded_leaf G X v n c g (M:derives G (ready X)) (BG:derives G (Le g (fwidth X)))
 (B:derives G (raw (obs X) (ranks X) n (unary (ArithmeticNormalConstructors.leaf_tag v) c) (ArithmeticRankedRedexProgram.stamp_leaf v g) (ArithmeticRankedRedexProgram.stamp_leaf v g) Zero)):
 derives G (guard (obs X) (binders X) n (unary (ArithmeticNormalConstructors.leaf_tag v) c) (ArithmeticRankedRedexProgram.stamp_leaf v g)).
Proof. pose (s:=locals n Zero Zero c Zero Zero Zero g Zero (ranks X)).
 destruct v;[eapply (guard_node _ (ArithmeticGuardedStampProgram.Leaf true) _ (selections X) _ s)|eapply (guard_node _ (ArithmeticGuardedStampProgram.Leaf false) _ (selections X) _ s)];
 first [component M|eapply and_left;eapply and_right;exact B|exact tt|intros i I;eapply (leaf_bound _ X _ n c g Zero Zero Zero B (zero _ _) (zero _ _) (zero _ _) BG);cbn in I;lia]. Defined.
Theorem sort G X n D c T (M:derives G (ready X)) (TY:derives G (typing (obs X) n D (unary TSort c) T)) (N:derives G (normal (obs X) n (unary TSort c))):
 derives G (output X n D (unary TSort c) Zero).
Proof.
 pose proof (ArithmeticRankStampNodes.leaf_at _ false _ _ _ _ _ _ Zero (and_left _ _ _ M) (and_left _ _ _ (and_right _ _ _ M)) TY N (zero _ _)) as b.
 eapply (close _ X _ _ _ _ Zero Zero);apply and_intro;[exact b|apply and_intro;[exact (guarded_leaf _ X false n c Zero M (zero _ _) b)|]].
 apply prove_all;intros J f m k a K A _ _;rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof (m _ M) as mm;rewrite ready_ren in mm;pose proof (m _ b) as u;rewrite ArithmeticRankStampWitness.payload_ren,ArithmeticArgumentPruning.unary_rename in u.
 pose (Q:=ren f X);pose (s:=locals (rn f n) k a (rn f c) Zero Zero Zero Zero Zero (ranks Q)).
 eapply (select _ ArithmeticSelectedStampProgram.SortLeaf (obs Q) (selections Q) (binders Q) s);[component mm|eapply and_left;eapply and_right;exact u|
 intros i I;eapply (leaf_bound _ Q false _ _ Zero k a Zero u K A (zero _ _) (zero _ _));cbn in I;lia|exact K|exact A|apply eq_reflexivity|exact tt].
Qed.
Definition var_row G X n c i k a g o (s:=locals n k a c i Zero Zero g Zero (ranks X))
 (M:derives G (ready X)) (B:derives G (raw (obs X) (ranks X) n (unary TVar c) g g Zero))
 (N:derives G (number (obs X) c i)) (K:derives G (Le k (fwidth X))) (A:derives G (Le a (fwidth X)))
 (BG:derives G (Le g (fwidth X))) (I:derives G (Eq i (ArithmeticSelectedStampProgram.index_for o s)))
 (E:derives G (Eq g (ArithmeticSelectedStampProgram.stamp (ArithmeticSelectedStampProgram.VarLeaf o) s)))
 (C:derives G (ArithmeticSelectedStampCases.constraints (ArithmeticSelectedStampProgram.VarLeaf o) s)):
 derives G (sel (obs X) (selections X) n k (unary TVar c) g a).
Proof.
 eapply ArithmeticFactTransport.transport;[|eapply (select _ (ArithmeticSelectedStampProgram.VarLeaf o) (obs X) (selections X) (binders X) s g Zero)].
 - repeat split;first [apply eq_reflexivity|apply symmetry;exact E|exact tt].
 - component M.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ B))];repeat split;first [apply eq_reflexivity|exact E|exact tt].
 - intros t J;eapply (leaf_bound _ X true n c g k a i B K A (ArithmeticRankStampChildren.num_width _ _ _ _ 1 N) BG);destruct o;cbn in J;lia.
 - exact K.
 - exact A.
 - exact C.
 - eapply ArithmeticFactTransport.transport;[|exact N];split;[apply eq_reflexivity|split;[exact I|exact tt]].
Defined.
Theorem variable G X n D c i T g U V b j z r (M:derives G (ready X)) (BG:derives G (Le g (fwidth X)))
 (TY:derives G (typing (obs X) n D (unary TVar c) T)) (NT:derives G (normal (obs X) n (unary TVar c))) (N:derives G (number (obs X) c i))
 (Q:derives G (request (obs X) n D T g U V b j z r)):derives G (output X n D (unary TVar c) g).
Proof.
 pose proof (ArithmeticRankStampNodes.leaf_at _ true _ _ _ _ _ _ g (and_left _ _ _ M) (and_left _ _ _ (and_right _ _ _ M)) TY NT BG) as raw0.
 eapply (close _ X _ _ _ _ g Zero);apply and_intro;[exact raw0|apply and_intro;[exact (guarded_leaf _ X true n c g M BG raw0)|]].
 apply prove_all;intros J f m k a K A KN TR;rewrite ArithmeticArgumentPruning.unary_rename.
 pose (Y:=ren f X);pose proof (m _ M) as mm;rewrite ready_ren in mm.
 pose proof (m _ raw0) as bb;rewrite ArithmeticRankStampWitness.payload_ren,ArithmeticArgumentPruning.unary_rename in bb.
 pose proof (m _ N) as nn;rewrite number_rename in nn;pose proof (m _ Q) as qq;rewrite request_rename in qq.
 pose proof (m _ TY) as ty;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in ty.
 assert (GG:derives J (Le (rn f g) (fwidth Y))) by exact (m _ BG).
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare J (rn f i) k)| |].
 - eapply or_elim;[eapply ArithmeticDiscreteOrder.discrete;apply here| |].
   + eapply (var_row _ Y _ _ (rn f i) _ _ _ Datatypes.Eq);try (do 2 apply under;assumption);try apply here;try apply eq_reflexivity.
     eapply ArithmeticSelectedDeclarationTransport.observe;[do 2 apply under;component mm|do 2 apply under;exact TR|do 2 apply under;exact ty| |do 2 apply under;exact qq].
     eapply ArithmeticFactTransport.transport;[|do 2 apply under;exact nn];split;[apply eq_reflexivity|split;[apply here|exact tt]].
   + eapply (var_row _ Y _ _ (rn f i) _ _ _ Lt);try (do 2 apply under;assumption);try apply eq_reflexivity.
     apply and_intro;[apply here|apply eq_reflexivity].
 - eapply (var_row _ Y _ _ (rn f i) _ _ _ Gt);try (apply under;assumption);try apply eq_reflexivity.
   apply and_intro;[apply here|apply eq_reflexivity].
Qed.
End ArithmeticSelectedStampLeaves.
Print Assumptions ArithmeticSelectedStampLeaves.sort.
Print Assumptions ArithmeticSelectedStampLeaves.variable.
