From Stdlib Require Import List.
(** Compare the two real classifier cuts, then install the signed conversion.
    Both paths have their own physical Code endpoints and signed proof. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptFiringDomain Require Operand.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptHitDeletion Require Principal.
From ManuscriptHitFamilies Require Transport.
From ManuscriptHitCommon Require Receiver Edge Finish.
From ManuscriptHitReturn Require Price.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation cut:=Computation.cut.
Local Abbreviation paired:=CertificateLabels.paired.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac carry_models m t :=
 let h:=fresh in pose proof(Models.move _ _ _ _ _ _ _ _ _ m t)as h;
 repeat rewrite Price.stage_ren in h;exact h.

Lemma argument G z R H K P X M n B D T Y u v b d e
 (src:Receiver.worlds G z R H K)(dst:Receiver.worlds G(Price.stage z)P X M)
 (left:derives G(cut z R u B T))(right:derives G(cut z R v D Y))
 (cb:derives G(Edge.code z H(Succ n)B b))(cd:derives G(Edge.code z H(Succ n)D d))
 (family:derives G(Edge.tree z H(Succ n)e b d))(args:derives G(Edge.path z H n u v)):
 derives G(Edge.path(Price.stage z)X n T Y).
Proof.
 eapply(Edge.read _ _ _ _ _ _ _ args);intros J f m l r p argl argr edge.
 rewrite Edge.path_ren,Price.stage_ren.
 assert(receiving:Receiver.worlds J(Price.stage(rn f z))(rn f P)(rn f X)(rn f M))
   by carry_models m dst.
 pose(source:=Models.move _ _ _ _ _ _ _ _ _ m src).
 pose proof(m _ left)as lc;pose proof(m _ right)as rc;rewrite Principal.cut_ren in lc,rc.
 pose proof(m _ cb)as lb;pose proof(m _ cd)as rb;pose proof(m _ family)as path.
 unfold Edge.code in lb,rb;unfold Edge.tree in path;rewrite fact_rename in lb,rb,path.
 exact(Transport.at_receiver J _ _ _ _ _ _ _ _ _ (reflexive _ _)(reflexive _ _)
  (Models.raw source)(Models.six source)(Models.raw receiving)(Models.six receiving)
  (Price.raw_fee _ _)(reflexive _ _)
  (rn f n)(rn f u)(rn f B)(rn f T)l(rn f b)(rn f v)(rn f D)(rn f Y)r(rn f d)
  (rn f e)p lc rc lb rb path argl argr edge).
Qed.
Theorem compare G z R H K P X M n B D T Y u v
 (src:Receiver.worlds G z R H K)(dst:Receiver.worlds G(Price.stage z)P X M)
 (left:derives G(cut z R u B T))(right:derives G(cut z R v D Y))
 (family:derives G(Edge.path z H(Succ n)B D))(arg:derives G(Edge.path z H n u v)):
 derives G(Edge.path(Price.stage z)X n T Y).
Proof.
 eapply(Edge.read _ _ _ _ _ _ _ family);intros J f m b d e cb cd path.
 rewrite Edge.path_ren,Price.stage_ren.
 pose proof(m _ left)as lc;pose proof(m _ right)as rc;rewrite Principal.cut_ren in lc,rc.
 pose proof(m _ arg)as args;rewrite Edge.path_ren in args.
 eapply argument;[carry_models m src|carry_models m dst|exact lc|exact rc|exact cb|exact cd|exact path|exact args].
Qed.

Theorem install G z R H K A S N U P X M n D E q x y T Y g
 (src:Receiver.worlds G z R H K)(equations:Receiver.worlds G(Price.stage z)A S N)
 (dst:Receiver.worlds G U P X M)(room:derives G(Le(Price.finish z)U))
 (row:derives G(paired z K z H n D E q x y T g))(got:derives G(Edge.path(Price.stage z)S n T Y)):
 derives G(Operand.held U X M n D E x y Y g).
Proof.
 eapply(Edge.read _ _ _ _ _ _ _ got);intros J f m l r p cl cr signed;rewrite Operand.held_ren.
 rewrite Price.stage_ren in cl,cr,signed.
 assert(eqns:Receiver.worlds J(Price.stage(rn f z))(rn f A)(rn f S)(rn f N)) by carry_models m equations.
 pose(source:=Models.move _ _ _ _ _ _ _ _ _ m src).
 pose proof(Models.move_row _ _ _ _ _ _ _ (fields[n;D;E;q;x;y;T;g](fun _=>Zero)) m row)as here.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;rewrite Price.finish_ren in fee.
 eapply Operand.put.
 exact(Finish.convert J (Price.stage(rn f z)) _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (rn f n)(rn f D)(rn f E)(rn f q)(rn f x)(rn f y)(rn f T)(rn f Y)(rn f g)l r p
   source(Models.raw eqns)(Models.six eqns)(Models.move _ _ _ _ _ _ _ _ _ m dst)
   (Receiver.same J _ _ (Price.six_fee _ _))(reflexive _ _)(reflexive _ _)fee here cl cr signed).
Qed.
