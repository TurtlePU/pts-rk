(** Assemble one common stamp for both children. A binder adds its own
    grade to the inherited checks without changing either child witness. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankStampApplication
 ArithmeticRankedRedexProgram ArithmeticBinaryConstructors ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarations ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarationTransport ArithmeticCallSyntax
 ArithmeticSelectedStampCases ArithmeticGuardedStampConstructors ArithmeticNormalizedFacts.
Module ArithmeticSelectedStampBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampStorage.ArithmeticSelectedStampStorage
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves.ArithmeticSelectedStampLeaves.
Local Abbreviation rn:=rename_term.
Local Abbreviation width:=ArithmeticRankStampWitness.width.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation Ext:=(binary GExtend).
Definition local_bounds G X n m D E x y i j l r h d k a g b (L:derives G (payload X n D x i l h)) (R:derives G (payload X m E y j r d))
 (K:derives G (Le k (width (obs X)))) (A:derives G (Le a (width (obs X)))) (B:derives G (Le b (width (obs X)))) (V:derives G (Le g (width (obs X)))):
 forall v,v<9->derives G (Le (locals n k a x y l r g b (ranks X) v) (carrier (obs X))).
Proof. pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ L))) as ll;pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ R))) as rr.
 apply locals_bound;first [exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 1 ll)|exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 2 ll)|
 exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 2 rr)|exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 ll)|
 exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 rr)|apply ArithmeticRankStampNodes.capacity;assumption]. Defined.
Definition btag (lam:bool):=if lam then TLam else TPi.
Definition root (lam:bool) g:=if lam then g else Zero.
Definition bit (lam:bool):=if lam then Succ Zero else Zero.
Theorem binder_at G X S1 lam n D x y U W T g a z l r i j h h' (M:derives G (ready X))
 (S0:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (TY:derives G (typing (obs X) n D (binary (btag lam) x y) T))
 (N:derives G (normal (obs X) n U)) (ST:derives G (sorted (obs X) n D U z a)) (CT:derives G (typing (obs X) (Succ n) (Ext D U) y W))
 (BA:derives G (Le a (width (obs X)))) (BG:derives G (Le g (width (obs X))))
 (L:derives G (payload X n D x i l h)) (R:derives G (payload X (Succ n) (Ext D U) y j r h'))
 (BD:derives G (if lam then And (Le (Succ a) g) (Le j g) else Eq Zero Zero)):
 derives G (payload X n D (binary (btag lam) x y) (root lam g) (bind (root lam g) a l r) (bit lam)).
Proof.
 pose proof (ArithmeticRankStampNodes.binder_at _ lam _ _ _ _ _ _ _ g a _ _ _ _ _ _ (and_left _ _ _ M)
 (and_left _ _ _ (and_right _ _ _ M)) TY BA BG (and_left _ _ _ L) (and_left _ _ _ R) BD) as b.
 assert (BG0:derives G (Le (root lam g) (width (obs X)))) by (destruct lam;[exact BG|apply zero]).
 pose (s:=locals n Zero Zero x y l r (root lam g) a (ranks X)).
 apply and_intro;[exact b|apply and_intro].
 - eapply (guard_node _ (ArithmeticGuardedStampProgram.Binder lam) (obs X) (selections X) (binders X) s (root lam g) (bit lam));
   [component M|exact (and_left _ _ _ (and_right _ _ _ b))| |split;[component L|component R]|].
   + intros v bv;eapply (local_bounds _ X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L R (zero _ _) (zero _ _) BA BG0);destruct lam;cbn in bv;lia.
   + eapply choose;[component R|apply zero|exact BA|apply zero|eapply ArithmeticSelectedDeclarationHead.introduce;[exact S0|exact N|exact ST]].
 - apply prove_all;intros J f m k v K V KN tr;rewrite ArithmeticBinaryConstructors.binary_rename.
   unfold bind;rewrite !ArithmeticCallSyntax.pair_rename.
   pose (X0:=ren f X);pose (nn:=rn f n);pose (gg:=rn f (root lam g));pose (aa:=rn f a);pose (ss:=locals nn k v (rn f x) (rn f y) (rn f l) (rn f r) gg aa (ranks X0)).
   pose proof (m _ M) as mm;rewrite ready_ren in mm;pose proof (m _ L) as ll;rewrite payload_ren in ll.
   pose proof (m _ R) as rr;rewrite payload_ren,ArithmeticBinaryConstructors.binary_rename in rr.
   pose proof (m _ CT) as ct;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in ct.
   pose proof (m _ ST) as st;rewrite sorted_rename in st;pose proof (m _ N) as nt;rewrite normal_rename in nt.
   pose proof (m _ b) as bb;rewrite ArithmeticRankStampWitness.payload_ren,ArithmeticBinaryConstructors.binary_rename in bb.
   unfold bind in bb;rewrite !ArithmeticCallSyntax.pair_rename in bb.
   eapply (select _ (ArithmeticSelectedStampProgram.Binder lam) (obs X0) (selections X0) (binders X0) ss gg (rn f (bit lam)));
    [component mm|exact (and_left _ _ _ (and_right _ _ _ bb))| |exact K|exact V|apply eq_reflexivity|split].
   + intros q H;eapply (local_bounds _ X0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ll rr K V (m _ BA) (m _ BG0));destruct lam;cbn in H;lia.
   + eapply choose;[component ll|exact K|exact V|exact KN|exact tr].
   + eapply choose;[component rr| |exact V|apply ArithmeticSuccessorDeductions.successor_monotone;exact KN|
     eapply ArithmeticSelectedDeclarationTransport.extend;[component mm|exact tr|exact nt|exact st|exact ct]].
     eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact KN|apply ArithmeticRankStampNodes.width_le;exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 ct)].
Qed.
Theorem binder G X S1 lam n D x y U W T g a z l r i j h h' (M:derives G (ready X))
 (S0:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (TY:derives G (typing (obs X) n D (binary (btag lam) x y) T))
 (N:derives G (normal (obs X) n U)) (ST:derives G (sorted (obs X) n D U z a)) (CT:derives G (typing (obs X) (Succ n) (Ext D U) y W))
 (BA:derives G (Le a (width (obs X)))) (BG:derives G (Le g (width (obs X))))
 (L:derives G (payload X n D x i l h)) (R:derives G (payload X (Succ n) (Ext D U) y j r h'))
 (BD:derives G (if lam then And (Le (Succ a) g) (Le j g) else Eq Zero Zero)):
 derives G (output X n D (binary (btag lam) x y) (root lam g)).
Proof. eapply close;exact (binder_at G X S1 lam n D x y U W T g a z l r i j h h' M S0 TY N ST CT BA BG L R BD). Qed.
Theorem application_at G X n D x y T g l r i j h h' (M:derives G (ready X))
 (TY:derives G (typing (obs X) n D (binary TApp x y) T)) (BG:derives G (Le g (width (obs X))))
 (AT:derives G (ArithmeticRankStampWitness.atomic (obs X) n x))
 (L:derives G (payload X n D x i l h)) (R:derives G (payload X n D y j r h'))
 (LT:derives G (Le (Succ j) i)) (LE:derives G (Le g i)):derives G (payload X n D (binary TApp x y) g (app g l r) Zero).
Proof.
 pose proof (ArithmeticRankStampApplication.application_at _ _ _ _ _ _ _ _ g _ _ _ _ _ _
 (and_left _ _ _ (and_right _ _ _ M)) TY BG AT (and_left _ _ _ L) (and_left _ _ _ R) LT LE) as b.
 pose (s:=locals n Zero Zero x y l r g Zero (ranks X)).
 apply and_intro;[exact b|apply and_intro].
 - eapply (guard_node _ ArithmeticGuardedStampProgram.ApplyNode (obs X) (selections X) (binders X) s g Zero);
   [component M|exact (and_left _ _ _ (and_right _ _ _ b))| |split;[component L|component R]|exact tt].
   intros v bv;eapply (local_bounds _ X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L R (zero _ _) (zero _ _) (zero _ _) BG);cbn in bv;lia.
 - apply prove_all;intros J f m k v K V KN tr;rewrite ArithmeticBinaryConstructors.binary_rename.
   unfold app;rewrite !ArithmeticCallSyntax.pair_rename.
   pose (Y:=ren f X);pose (ss:=locals (rn f n) k v (rn f x) (rn f y) (rn f l) (rn f r) (rn f g) Zero (ranks Y)).
   pose proof (m _ M) as mm;rewrite ready_ren in mm;pose proof (m _ L) as ll;rewrite payload_ren in ll.
   pose proof (m _ R) as rr;rewrite payload_ren in rr.
   pose proof (m _ b) as bb;rewrite ArithmeticRankStampWitness.payload_ren,ArithmeticBinaryConstructors.binary_rename in bb.
   unfold app in bb;rewrite !ArithmeticCallSyntax.pair_rename in bb.
   eapply (select _ ArithmeticSelectedStampProgram.AppNode (obs Y) (selections Y) (binders Y) ss (rn f g) Zero);
   [component mm|exact (and_left _ _ _ (and_right _ _ _ bb))| |exact K|exact V|apply eq_reflexivity|split].
   + intros q H;eapply (local_bounds _ Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ll rr K V (zero _ _) (m _ BG));cbn in H;lia.
   + eapply choose;[component ll|exact K|exact V|exact KN|exact tr].
   + eapply choose;[component rr|exact K|exact V|exact KN|exact tr].
Qed.
Theorem application G X n D x y T g l r i j h h' (M:derives G (ready X))
 (TY:derives G (typing (obs X) n D (binary TApp x y) T)) (BG:derives G (Le g (width (obs X))))
 (AT:derives G (ArithmeticRankStampWitness.atomic (obs X) n x))
 (L:derives G (payload X n D x i l h)) (R:derives G (payload X n D y j r h'))
 (LT:derives G (Le (Succ j) i)) (LE:derives G (Le g i)):derives G (output X n D (binary TApp x y) g).
Proof. eapply close;exact (application_at G X n D x y T g l r i j h h' M TY BG AT L R LT LE). Qed.
End ArithmeticSelectedStampBranches.
Print Assumptions ArithmeticSelectedStampBranches.binder.
Print Assumptions ArithmeticSelectedStampBranches.application.
