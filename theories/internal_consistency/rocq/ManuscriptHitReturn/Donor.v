(** Include both classifier cuts and paths in the same model before comparing. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptFiringDomain Require Operand.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptHitDeletion Require Principal.
From ManuscriptHitCommon Require Receiver Edge.
From ManuscriptHitReturn Require Family Price.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation cut:=Computation.cut.
Local Abbreviation paired:=CertificateLabels.paired.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac carry m s:=exact(Models.move _ _ _ _ _ _ _ _ _ m s).

Lemma finish G z R H K U P X M n D E q x y T Y g u v B C
 (src:Receiver.worlds G z R H K)(dst:Receiver.worlds G U P X M)(room:derives G(Le(Price.finish z)U))
 (row:derives G(paired z K z H n D E q x y T g))(left:derives G(cut z R u B T))
 (right:derives G(cut z R v C Y))(family:derives G(Edge.path z H(Succ n)B C))
 (arg:derives G(Edge.path z H n u v)):derives G(Operand.held U X M n D E x y Y g).
Proof.
 eapply(Receiver.allocate G(Price.stage z));intros J f m P' H' K' _ _ _ eqns.
 rewrite Price.stage_ren in eqns;rewrite Operand.held_ren.
 pose proof(m _ left)as lc;pose proof(m _ right)as rc;rewrite Principal.cut_ren in lc,rc.
 pose proof(m _ family)as bc;pose proof(m _ arg)as uv;rewrite Edge.path_ren in bc,uv.
 pose(source:=Models.move _ _ _ _ _ _ _ _ _ m src).
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;rewrite Price.finish_ren in fee.
 pose proof(Models.move_row _ _ _ _ _ _ _ (fields[n;D;E;q;x;y;T;g](fun _=>Zero)) m row)as here.
 eapply Family.install;[exact source|exact eqns|carry m dst|exact fee|exact here|].
 exact(Family.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source eqns lc rc bc uv).
Qed.

Theorem receive G z W R V H L K W' R' V' H' L' K' U P X M n D E q x y T Y g u v B C
 (src:Models.models G W R V H L K)(del:Models.models G W' R' V' H' L' K')
 (dst:Receiver.worlds G U P X M)(old:Receiver.covers G W V L z)(gen:Receiver.covers G W' V' L' z)
 (room:derives G(Le(Price.finish z)U))(row:derives G(paired L' K' V' H' n D E q x y T g))
 (left:derives G(cut W' R' u B T))(right:derives G(cut W R v C Y))
 (family:derives G(Edge.path V H(Succ n)B C))(arg:derives G(Edge.path V H n u v)):
 derives G(Operand.held U X M n D E x y Y g).
Proof.
 eapply(Receiver.allocate G z);intros J f m raw six labels _ _ _ common;rewrite Operand.held_ren.
 pose(source:=Models.move _ _ _ _ _ _ _ _ _ m src);pose(done:=Models.move _ _ _ _ _ _ _ _ _ m del).
 pose(lo:=Receiver.move _ _ _ _ _ _ _ m old);pose(hi:=Receiver.move _ _ _ _ _ _ _ m gen).
 pose proof(m _ left)as lc;pose proof(m _ right)as rc;rewrite Principal.cut_ren in lc,rc.
 pose proof(m _ family)as bc;pose proof(m _ arg)as uv;rewrite Edge.path_ren in bc,uv.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;rewrite Price.finish_ren in fee.
 pose proof(Models.move_row _ _ _ _ _ _ _ (fields[n;D;E;q;x;y;T;g](fun _=>Zero)) m row)as here.
 eapply(finish J (rn f z)raw six labels (rn f U)(rn f P)(rn f X)(rn f M)
   (rn f n)(rn f D)(rn f E)(rn f q)(rn f x)(rn f y)(rn f T)(rn f Y)(rn f g)
   (rn f u)(rn f v)(rn f B)(rn f C) common);[carry m dst|exact fee| | | | |].
 - eapply Receiver.pair;[exact done|exact common|exact hi|exact here].
 - eapply Receiver.raw_row;[exact done|exact common|exact hi|exact lc].
 - eapply Receiver.raw_row;[exact source|exact common|exact lo|exact rc].
 - eapply Edge.move;[exact source|exact common|exact lo|exact bc].
 - eapply Edge.move;[exact source|exact common|exact lo|exact uv].
Qed.
