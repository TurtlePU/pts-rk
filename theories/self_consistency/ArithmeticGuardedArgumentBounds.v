(** The guarded worker price depends only on the four carrier bounds.
    Model table witnesses therefore need no additional tower space. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup ArithmeticFusedZeroSelection ArithmeticFusedZeroObserved ArithmeticFusedRankOneBeta ArithmeticTypedSingleModelLimits ArithmeticTypedSingleSetup ArithmeticTypedLiftModelLimits ArithmeticTypedModelSyntax ArithmeticGuardedArgumentCarriers.
Module ArithmeticGuardedArgumentBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Record same (P Q:parameters):Prop:=Same {sx:syntax_bound P=syntax_bound Q; nx:normal_bound P=normal_bound Q; wx:worker_bound P=worker_bound Q; ex:entry_bound P=entry_bound Q}.
Lemma instance s t r v h i R V H I (E:s=t):same (ArithmeticTypedModelSyntax.instance s r v h i)(ArithmeticTypedModelSyntax.instance t R V H I).
Proof. subst;constructor;reflexivity. Qed.
Section Components.
Variables (O K P Q:parameters)(U:same O P)(V:same K Q).
Local Ltac bounds:=repeat first [rewrite (sx _ _ U)|rewrite (nx _ _ U)|rewrite (wx _ _ U)|rewrite (ex _ _ U)|rewrite (sx _ _ V)|rewrite (nx _ _ V)|rewrite (wx _ _ V)|rewrite (ex _ _ V)].
Lemma old : ArithmeticFusedZeroSelection.old O=ArithmeticFusedZeroSelection.old P.
Proof. unfold ArithmeticFusedZeroSelection.old;bounds;reflexivity. Qed.
Lemma entry k n E: ArithmeticFusedZeroSelection.entry O k n E=ArithmeticFusedZeroSelection.entry P k n E.
Proof. unfold ArithmeticFusedZeroSelection.entry;rewrite !old;bounds;reflexivity. Qed.
Lemma work k n E L: ArithmeticFusedZeroSelection.work O K k n E L=ArithmeticFusedZeroSelection.work P Q k n E L.
Proof. unfold ArithmeticFusedZeroSelection.work;rewrite !entry;bounds;reflexivity. Qed.
Lemma log k C n D E L: ArithmeticFusedZeroSelection.log O K k C n D E L=ArithmeticFusedZeroSelection.log P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroSelection.log;rewrite !work;bounds;reflexivity. Qed.
Lemma base k n E L: ArithmeticFusedZeroSelection.base O K k n E L=ArithmeticFusedZeroSelection.base P Q k n E L.
Proof. unfold ArithmeticFusedZeroSelection.base;rewrite !old,!work;bounds;reflexivity. Qed.
Lemma data k C n D E L: ArithmeticFusedZeroSelection.data O K k C n D E L=ArithmeticFusedZeroSelection.data P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroSelection.data;rewrite !log;bounds;reflexivity. Qed.
Lemma helpers k C n D E L: ArithmeticFusedZeroSelection.helpers O K k C n D E L=ArithmeticFusedZeroSelection.helpers P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroSelection.helpers;rewrite !base,!log;bounds;reflexivity. Qed.
Lemma width k n E: ArithmeticFusedZeroSelection.width O k n E=ArithmeticFusedZeroSelection.width P k n E.
Proof. unfold ArithmeticFusedZeroSelection.width;rewrite !entry;bounds;reflexivity. Qed.
Lemma terminal_size k C n D E L: ArithmeticFusedZeroSelection.terminal_size O K k C n D E L=ArithmeticFusedZeroSelection.terminal_size P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroSelection.terminal_size;rewrite !base,!log,!width;bounds;reflexivity. Qed.
Lemma source_syntax_size k C n D E L: ArithmeticFusedZeroSelection.source_syntax_size O K k C n D E L=ArithmeticFusedZeroSelection.source_syntax_size P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroSelection.source_syntax_size;rewrite !old,!helpers,!data;bounds;reflexivity. Qed.
Lemma source_normal_size k C n D E L: ArithmeticFusedZeroSelection.source_normal_size O K k C n D E L=ArithmeticFusedZeroSelection.source_normal_size P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroSelection.source_normal_size;rewrite !old,!helpers,!data;bounds;reflexivity. Qed.
Lemma terminal_instance k C n D E L: ArithmeticFusedZeroSelection.terminal_instance O K k C n D E L=ArithmeticFusedZeroSelection.terminal_instance P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroSelection.terminal_instance;rewrite !terminal_size;bounds;reflexivity. Qed.
Lemma target_size k C n D E L: ArithmeticFusedZeroSelection.target_size O K k C n D E L=ArithmeticFusedZeroSelection.target_size P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroSelection.target_size;rewrite !terminal_instance,!source_syntax_size,!source_normal_size,!width,!data;bounds;reflexivity. Qed.
Lemma ceiling k C n D E L: ArithmeticFusedZeroObserved.ceiling O K k C n D E L=ArithmeticFusedZeroObserved.ceiling P Q k C n D E L.
Proof. unfold ArithmeticFusedZeroObserved.ceiling;rewrite !terminal_size,!target_size,!helpers,!data,!source_syntax_size,!source_normal_size;bounds;reflexivity. Qed.
Lemma worker n D t A C u: ArithmeticFusedRankOneBeta.worker O K n D t A C u=ArithmeticFusedRankOneBeta.worker P Q n D t A C u.
Proof. unfold ArithmeticFusedRankOneBeta.worker;rewrite !ceiling;bounds;reflexivity. Qed.
Lemma expense n D a t A C u: ArithmeticFusedRankOneBeta.expense O K n D a t A C u=ArithmeticFusedRankOneBeta.expense P Q n D a t A C u.
Proof. unfold ArithmeticFusedRankOneBeta.expense;rewrite !worker;bounds;reflexivity. Qed.
End Components.
Local Abbreviation ins:=ArithmeticTypedSingleModelLimits.instance.
Local Abbreviation zero_layout P:=(ins P Zero Zero Zero Zero Zero Zero Zero (fun _=>Zero)).
Local Abbreviation Y:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation T:=ArithmeticTypedSingleSetup.target.
Lemma younger P R V IR IV IT IU IA a:same (Y (ins P R V IR IV IT IU IA a)) (Y (zero_layout P)).
Proof. apply instance;reflexivity. Qed.
Lemma output P R V IR IV IT IU IA a:same (T (ins P R V IR IV IT IU IA a)) (T (zero_layout P)).
Proof. apply instance;reflexivity. Qed.
Lemma independent P n D A t C U c R V IR IV IT IU IA a:
 ArithmeticGuardedArgumentCarriers.budget (ins P R V IR IV IT IU IA a) n D A t C U c=
 ArithmeticGuardedArgumentCarriers.budget (zero_layout P) n D A t C U c.
Proof.
 unfold ArithmeticGuardedArgumentCarriers.budget.
 rewrite !(expense _ _ _ _ (younger P R V IR IV IT IU IA a)(output P R V IR IV IT IU IA a));reflexivity.
Qed.
End ArithmeticGuardedArgumentBounds.
