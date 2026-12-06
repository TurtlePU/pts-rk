(** Discharge either value of the actual post-child flag. A positive
    total count is compatible with a zero flag at this application. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveRouting Require Import Settings Recursion.
From ManuscriptPositiveDescent Require Fire.
From ManuscriptDegreeDescent Require KeptApplication.
From ManuscriptArithmeticPass Require DegreeProgram PassStep Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticMaximumFunctionality ArithmeticDiscreteOrder ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Lemma replace_flag G e F l U v x y c d (E:derives G(Eq c d))(P:derives G(link e F l U v x y c)):
 derives G(link e F l U v x y d).
Proof. eapply(ArithmeticFactTransport.transport _ _ _ _ [Succ(e 4);F;l;U;v;x;y;c]);[|exact P].
 repeat split;first[apply eq_reflexivity|exact E|exact tt]. Qed.
Lemma kept G e F l U v x y z (M:derives G(models e))(Z:derives G(range e z))
 (Fcap:derives G(cap e F l(Succ(e 4))(e 4)))(Ucap:derives G(cap e U v(e 2)(e 4)))
 (row:derives G(link e F l U v x y Zero)):derives G(cap e x y z(e 4)).
Proof. eapply KeptApplication.descend;[exact(L _ _ _(Settings.ready _ _ M))|exact(dest_pass _ _ M)|exact(raw _ _ M)|
 exact Fcap|exact Ucap|exact(copied _ _ M _ _ row)|].
 exact(Fire.pay _ _ _ _ _ _ _ _ _ (Settings.ready _ _ M)(field _ _ _ _ 5 M row)(field _ _ _ _ 6 M row)(R _ _ _ Z)).
Qed.
Lemma hit G funding (get:service funding) e a h v F l U w x y cf cu c z
 (A:derives G(subst_formula e funding))(M:derives G(models e))(Z:derives G(range e z))
 (P:site G e a h v F l U w x y cf cu c)
 (Fcap:derives G(cap e F l(Succ(e 4))(e 4)))(Ucap:derives G(cap e U w(e 2)(e 4))):derives G(cap e x y z(e 4)).
Proof.
 destruct P as [parent op arg orig allp ps pu row].
 pose(pkt:=get G e a h v F l U w x y cf cu c A M(Build_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent op arg orig allp ps pu row)).
 pose(linked:=copied _ _ M _ _ row).
 pose(maxrow:=Settings.original _ _ M _ _ (orig 2 _ _ eq_refl)).
 eapply(open_packet _ _ _ _ _ _ _ _ _ _ pkt);intros J f m qF qU qY B formed.
 pose proof(m _ M)as mm;rewrite models_ren in mm.
 pose proof(m _ maxrow)as rank;rewrite fact_rename in rank.
 pose proof(m _ linked)as lk;rewrite fact_rename in lk.
 pose proof(m _ Fcap)as fc;pose proof(m _ Ucap)as uc;rewrite cap_ren in fc,uc.
 rewrite cap_ren;eapply Fire.descend;[exact(Settings.ready _ _ mm)|exact(dest_pass _ _ mm)|exact(dest_typing _ _ mm)|exact(dest_labels _ _ mm)|
 exact(L _ _ _ formed)|exact(L _ _ _(R _ _ _ formed))|exact(R _ _ _(R _ _ _ formed))|exact rank|exact fc|exact uc|exact lk|
 exact(m _ (L _ _ _ Z))|exact(m _ (R _ _ _ Z))].
Qed.
Lemma flags G e F l U v x y c Z(M:derives G(models e))(row:derives G(link e F l U v x y c))
 (stay:forall J,(forall A,derives G A->derives J A)->derives J(link e F l U v x y Zero)->derives J Z)
 (fire:forall J,(forall A,derives G A->derives J A)->derives J(link e F l U v x y(Succ Zero))->derives J Z):derives G Z.
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete G Zero c(zero _ _))| |].
 - apply stay;[intros;apply under;assumption|eapply replace_flag;[apply symmetry,here|apply under;exact row]].
 - apply fire;[intros;apply under;assumption|eapply replace_flag;[|apply under;exact row]].
   apply ArithmeticMaximumFunctionality.antisymmetric;[apply under;exact(PassStep.limit_flag _ _ _ _ _ _ _ _ _ _ _ _ _ (phy_pass _ _ M)row)|apply here].
Qed.
