(** Carry the principal receipt through a further witness extension. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachPacket Require Packet.
From ManuscriptHitDeletion Require Receipt Principal.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Lemma move G J f U mid a x y C R H K S q (m:ArithmeticSourceModelWitnesses.extends G J f)
 (r:Receipt.result G U mid a x y C R H K S q):
 Receipt.result J(rn f U)(rn f mid)(act f a)(rn f x)(rn f y)(rn f C)
   (rn f R)(rn f H)(rn f K)(rn f S)(rn f q).
Proof.
 destruct r as [tables store sub mark family pair row xb yb cb qb rb hb kb sb].
 assert (rw:rn f(Room.raw mid)=Room.raw(rn f mid)) by apply ArithmeticTermTowerBounds.iterate_rename.
 assert (tw:rn f(Room.six mid)=Room.six(rn f mid)) by apply ArithmeticTermTowerBounds.iterate_rename.
 assert (lw:rn f(Room.marks mid)=Room.marks(rn f mid)) by apply ArithmeticTermTowerBounds.iterate_rename.
 constructor.
 - rewrite <-rw,<-tw,<-lw;exact(Models.move _ _ _ _ _ _ _ _ _ m tables).
 - pose proof(m _ store)as h;rewrite Rewrite.table_ren,tw in h;exact h.
 - pose proof(m _ sub)as h;rewrite Principal.cut_ren,rw in h;exact h.
 - pose proof(m _ mark)as h;rewrite Principal.cut_ren,rw in h;exact h.
 - pose proof(m _ family)as h;rewrite Principal.cut_ren,rw in h;exact h.
 - pose proof(m _ pair)as h;rewrite Result.pair_ren,tw,lw in h;exact h.
 - pose proof(m _ row)as h;unfold Rewrite.row in h;rewrite fact_rename in h;
   cbn [List.map rename_term] in h;rewrite tw,ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - exact(m _ xb).
 - exact(m _ yb).
 - exact(m _ cb).
 - rewrite <-tw;exact(m _ qb).
 - rewrite <-Packet.bill_ren;exact(m _ rb).
 - rewrite <-Packet.bill_ren;exact(m _ hb).
 - rewrite <-Packet.bill_ren;exact(m _ kb).
 - rewrite <-Packet.bill_ren;exact(m _ sb).
Qed.

Lemma move_wires G J f W V L a x y C R H K S q (m:ArithmeticSourceModelWitnesses.extends G J f)
 (r:Principal.at_wires G W V L a x y C R H K S q):
 Principal.at_wires J(rn f W)(rn f V)(rn f L)(act f a)(rn f x)(rn f y)(rn f C)
   (rn f R)(rn f H)(rn f K)(rn f S)(rn f q).
Proof.
 unfold Principal.at_wires;rewrite <-Principal.bound_ren,<-Principal.mid_ren;exact(move _ _ _ _ _ _ _ _ _ _ _ _ _ _ m r).
Qed.

Definition read_fields {G U mid a x y C R H K S q} (r:Receipt.result G U mid a x y C R H K S q):
 (Models.models G(Room.raw mid)R(Room.six mid)H(Room.marks mid)K *
  derives G(CertificateLabels.paired(Room.marks mid)K(Room.six mid)H(a 0)(a 1)(a 2)q x y C(a 9)) *
  derives G(Computation.cut(Room.raw mid)R(a 11)(a 8)C) *
  derives G(Rewrite.row(Room.six mid)S(ArithmeticTermTowerBounds.iterate 1088 mid)(a 10)(a 5)q))%type.
Proof.
 destruct r as [models store sub mark cls pair row xb yb cb qb rb hb kb sb].
 exact (models,pair,cls,row).
Defined.
Print Assumptions move_wires.
