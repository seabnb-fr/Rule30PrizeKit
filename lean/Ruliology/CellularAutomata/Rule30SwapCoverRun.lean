module
public import Ruliology.CellularAutomata.Rule30SwapCoverSound
public import Ruliology.CellularAutomata.Rule30Certificates.SwapCoverData
/-! Generated chain of checked inclusions, with four unconstrained readings. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SwapCoverRun
open Rule30SwapCover Rule30SwapCoverSound Rule30SwapCoverData
open Rule30PeriodTwoSideways (u)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem impossible (R : Nat → Bool) (s : Nat)
    (obs : ∀ t, 6 ≤ t → t ≤ 132 → want t = 2 ∨ (u R (s+t)).toNat = want t) : False := by
  obtain ⟨x,hx,f⟩ := packed R (2*(s+6)+1) 10
  have h6 : InCover R (s+6) c6 :=
    hit_sound f (List.all_eq_true.mp startCheck x (List.mem_range.mpr hx))
  have h7 : InCover R (s+7) c7 := move edge6 (obs 6 (by decide) (by decide)) h6
  have h8 : InCover R (s+8) c8 := move edge7 (obs 7 (by decide) (by decide)) h7
  have h9 : InCover R (s+9) c9 := move edge8 (obs 8 (by decide) (by decide)) h8
  have h10 : InCover R (s+10) c10 := move edge9 (obs 9 (by decide) (by decide)) h9
  have h11 : InCover R (s+11) c11 := move edge10 (obs 10 (by decide) (by decide)) h10
  have h12 : InCover R (s+12) c12 := move edge11 (obs 11 (by decide) (by decide)) h11
  have h13 : InCover R (s+13) c13 := move edge12 (obs 12 (by decide) (by decide)) h12
  have h14 : InCover R (s+14) c14 := move edge13 (obs 13 (by decide) (by decide)) h13
  have h15 : InCover R (s+15) c15 := move edge14 (obs 14 (by decide) (by decide)) h14
  have h16 : InCover R (s+16) c16 := move edge15 (obs 15 (by decide) (by decide)) h15
  have h17 : InCover R (s+17) c17 := move edge16 (obs 16 (by decide) (by decide)) h16
  have h18 : InCover R (s+18) c18 := move edge17 (obs 17 (by decide) (by decide)) h17
  have h19 : InCover R (s+19) c19 := move edge18 (obs 18 (by decide) (by decide)) h18
  have h20 : InCover R (s+20) c20 := move edge19 (obs 19 (by decide) (by decide)) h19
  have h21 : InCover R (s+21) c21 := move edge20 (obs 20 (by decide) (by decide)) h20
  have h22 : InCover R (s+22) c22 := move edge21 (obs 21 (by decide) (by decide)) h21
  have h23 : InCover R (s+23) c23 := move edge22 (obs 22 (by decide) (by decide)) h22
  have h24 : InCover R (s+24) c24 := move edge23 (obs 23 (by decide) (by decide)) h23
  have h25 : InCover R (s+25) c25 := move edge24 (obs 24 (by decide) (by decide)) h24
  have h26 : InCover R (s+26) c26 := move edge25 (obs 25 (by decide) (by decide)) h25
  have h27 : InCover R (s+27) c27 := move edge26 (obs 26 (by decide) (by decide)) h26
  have h28 : InCover R (s+28) c28 := move edge27 (obs 27 (by decide) (by decide)) h27
  have h29 : InCover R (s+29) c29 := move edge28 (obs 28 (by decide) (by decide)) h28
  have h30 : InCover R (s+30) c30 := move edge29 (obs 29 (by decide) (by decide)) h29
  have h31 : InCover R (s+31) c31 := move edge30 (obs 30 (by decide) (by decide)) h30
  have h32 : InCover R (s+32) c32 := move edge31 (obs 31 (by decide) (by decide)) h31
  have h33 : InCover R (s+33) c33 := move edge32 (obs 32 (by decide) (by decide)) h32
  have h34 : InCover R (s+34) c34 := move edge33 (obs 33 (by decide) (by decide)) h33
  have h35 : InCover R (s+35) c35 := move edge34 (obs 34 (by decide) (by decide)) h34
  have h36 : InCover R (s+36) c36 := move edge35 (obs 35 (by decide) (by decide)) h35
  have h37 : InCover R (s+37) c37 := move edge36 (obs 36 (by decide) (by decide)) h36
  have h38 : InCover R (s+38) c38 := move edge37 (obs 37 (by decide) (by decide)) h37
  have h39 : InCover R (s+39) c39 := move edge38 (obs 38 (by decide) (by decide)) h38
  have h40 : InCover R (s+40) c40 := move edge39 (obs 39 (by decide) (by decide)) h39
  have h41 : InCover R (s+41) c41 := move edge40 (obs 40 (by decide) (by decide)) h40
  have h42 : InCover R (s+42) c42 := move edge41 (obs 41 (by decide) (by decide)) h41
  have h43 : InCover R (s+43) c43 := move edge42 (obs 42 (by decide) (by decide)) h42
  have h44 : InCover R (s+44) c44 := move edge43 (obs 43 (by decide) (by decide)) h43
  have h45 : InCover R (s+45) c45 := move edge44 (obs 44 (by decide) (by decide)) h44
  have h46 : InCover R (s+46) c46 := move edge45 (obs 45 (by decide) (by decide)) h45
  have h47 : InCover R (s+47) c47 := move edge46 (obs 46 (by decide) (by decide)) h46
  have h48 : InCover R (s+48) c48 := move edge47 (obs 47 (by decide) (by decide)) h47
  have h49 : InCover R (s+49) c49 := move edge48 (obs 48 (by decide) (by decide)) h48
  have h50 : InCover R (s+50) c50 := move edge49 (obs 49 (by decide) (by decide)) h49
  have h51 : InCover R (s+51) c51 := move edge50 (obs 50 (by decide) (by decide)) h50
  have h52 : InCover R (s+52) c52 := move edge51 (obs 51 (by decide) (by decide)) h51
  have h53 : InCover R (s+53) c53 := move edge52 (obs 52 (by decide) (by decide)) h52
  have h54 : InCover R (s+54) c54 := move edge53 (obs 53 (by decide) (by decide)) h53
  have h55 : InCover R (s+55) c55 := move edge54 (obs 54 (by decide) (by decide)) h54
  have h56 : InCover R (s+56) c56 := move edge55 (obs 55 (by decide) (by decide)) h55
  have h57 : InCover R (s+57) c57 := move edge56 (obs 56 (by decide) (by decide)) h56
  have h58 : InCover R (s+58) c58 := move edge57 (obs 57 (by decide) (by decide)) h57
  have h59 : InCover R (s+59) c59 := move edge58 (obs 58 (by decide) (by decide)) h58
  have h60 : InCover R (s+60) c60 := move edge59 (obs 59 (by decide) (by decide)) h59
  have h61 : InCover R (s+61) c61 := move edge60 (obs 60 (by decide) (by decide)) h60
  have h62 : InCover R (s+62) c62 := move edge61 (obs 61 (by decide) (by decide)) h61
  have h63 : InCover R (s+63) c63 := move edge62 (obs 62 (by decide) (by decide)) h62
  have h64 : InCover R (s+64) c64 := move edge63 (obs 63 (by decide) (by decide)) h63
  have h65 : InCover R (s+65) c65 := move edge64 (obs 64 (by decide) (by decide)) h64
  have h66 : InCover R (s+66) c66 := move edge65 (obs 65 (by decide) (by decide)) h65
  have h67 : InCover R (s+67) c67 := move edge66 (obs 66 (by decide) (by decide)) h66
  have h68 : InCover R (s+68) c68 := move edge67 (obs 67 (by decide) (by decide)) h67
  have h69 : InCover R (s+69) c69 := move edge68 (obs 68 (by decide) (by decide)) h68
  have h70 : InCover R (s+70) c70 := move edge69 (obs 69 (by decide) (by decide)) h69
  have h71 : InCover R (s+71) c71 := move edge70 (obs 70 (by decide) (by decide)) h70
  have h72 : InCover R (s+72) c72 := move edge71 (obs 71 (by decide) (by decide)) h71
  have h73 : InCover R (s+73) c73 := move edge72 (obs 72 (by decide) (by decide)) h72
  have h74 : InCover R (s+74) c74 := move edge73 (obs 73 (by decide) (by decide)) h73
  have h75 : InCover R (s+75) c75 := move edge74 (obs 74 (by decide) (by decide)) h74
  have h76 : InCover R (s+76) c76 := move edge75 (obs 75 (by decide) (by decide)) h75
  have h77 : InCover R (s+77) c77 := move edge76 (obs 76 (by decide) (by decide)) h76
  have h78 : InCover R (s+78) c78 := move edge77 (obs 77 (by decide) (by decide)) h77
  have h79 : InCover R (s+79) c79 := move edge78 (obs 78 (by decide) (by decide)) h78
  have h80 : InCover R (s+80) c80 := move edge79 (obs 79 (by decide) (by decide)) h79
  have h81 : InCover R (s+81) c81 := move edge80 (obs 80 (by decide) (by decide)) h80
  have h82 : InCover R (s+82) c82 := move edge81 (obs 81 (by decide) (by decide)) h81
  have h83 : InCover R (s+83) c83 := move edge82 (obs 82 (by decide) (by decide)) h82
  have h84 : InCover R (s+84) c84 := move edge83 (obs 83 (by decide) (by decide)) h83
  have h85 : InCover R (s+85) c85 := move edge84 (obs 84 (by decide) (by decide)) h84
  have h86 : InCover R (s+86) c86 := move edge85 (obs 85 (by decide) (by decide)) h85
  have h87 : InCover R (s+87) c87 := move edge86 (obs 86 (by decide) (by decide)) h86
  have h88 : InCover R (s+88) c88 := move edge87 (obs 87 (by decide) (by decide)) h87
  have h89 : InCover R (s+89) c89 := move edge88 (obs 88 (by decide) (by decide)) h88
  have h90 : InCover R (s+90) c90 := move edge89 (obs 89 (by decide) (by decide)) h89
  have h91 : InCover R (s+91) c91 := move edge90 (obs 90 (by decide) (by decide)) h90
  have h92 : InCover R (s+92) c92 := move edge91 (obs 91 (by decide) (by decide)) h91
  have h93 : InCover R (s+93) c93 := move edge92 (obs 92 (by decide) (by decide)) h92
  have h94 : InCover R (s+94) c94 := move edge93 (obs 93 (by decide) (by decide)) h93
  have h95 : InCover R (s+95) c95 := move edge94 (obs 94 (by decide) (by decide)) h94
  have h96 : InCover R (s+96) c96 := move edge95 (obs 95 (by decide) (by decide)) h95
  have h97 : InCover R (s+97) c97 := move edge96 (obs 96 (by decide) (by decide)) h96
  have h98 : InCover R (s+98) c98 := move edge97 (obs 97 (by decide) (by decide)) h97
  have h99 : InCover R (s+99) c99 := move edge98 (obs 98 (by decide) (by decide)) h98
  have h100 : InCover R (s+100) c100 := move edge99 (obs 99 (by decide) (by decide)) h99
  have h101 : InCover R (s+101) c101 := move edge100 (obs 100 (by decide) (by decide)) h100
  have h102 : InCover R (s+102) c102 := move edge101 (obs 101 (by decide) (by decide)) h101
  have h103 : InCover R (s+103) c103 := move edge102 (obs 102 (by decide) (by decide)) h102
  have h104 : InCover R (s+104) c104 := move edge103 (obs 103 (by decide) (by decide)) h103
  have h105 : InCover R (s+105) c105 := move edge104 (obs 104 (by decide) (by decide)) h104
  have h106 : InCover R (s+106) c106 := move edge105 (obs 105 (by decide) (by decide)) h105
  have h107 : InCover R (s+107) c107 := move edge106 (obs 106 (by decide) (by decide)) h106
  have h108 : InCover R (s+108) c108 := move edge107 (obs 107 (by decide) (by decide)) h107
  have h109 : InCover R (s+109) c109 := move edge108 (obs 108 (by decide) (by decide)) h108
  have h110 : InCover R (s+110) c110 := move edge109 (obs 109 (by decide) (by decide)) h109
  have h111 : InCover R (s+111) c111 := move edge110 (obs 110 (by decide) (by decide)) h110
  have h112 : InCover R (s+112) c112 := move edge111 (obs 111 (by decide) (by decide)) h111
  have h113 : InCover R (s+113) c113 := move edge112 (obs 112 (by decide) (by decide)) h112
  have h114 : InCover R (s+114) c114 := move edge113 (obs 113 (by decide) (by decide)) h113
  have h115 : InCover R (s+115) c115 := move edge114 (obs 114 (by decide) (by decide)) h114
  have h116 : InCover R (s+116) c116 := move edge115 (obs 115 (by decide) (by decide)) h115
  have h117 : InCover R (s+117) c117 := move edge116 (obs 116 (by decide) (by decide)) h116
  have h118 : InCover R (s+118) c118 := move edge117 (obs 117 (by decide) (by decide)) h117
  have h119 : InCover R (s+119) c119 := move edge118 (obs 118 (by decide) (by decide)) h118
  have h120 : InCover R (s+120) c120 := move edge119 (obs 119 (by decide) (by decide)) h119
  have h121 : InCover R (s+121) c121 := move edge120 (obs 120 (by decide) (by decide)) h120
  have h122 : InCover R (s+122) c122 := move edge121 (obs 121 (by decide) (by decide)) h121
  have h123 : InCover R (s+123) c123 := move edge122 (obs 122 (by decide) (by decide)) h122
  have h124 : InCover R (s+124) c124 := move edge123 (obs 123 (by decide) (by decide)) h123
  have h125 : InCover R (s+125) c125 := move edge124 (obs 124 (by decide) (by decide)) h124
  have h126 : InCover R (s+126) c126 := move edge125 (obs 125 (by decide) (by decide)) h125
  have h127 : InCover R (s+127) c127 := move edge126 (obs 126 (by decide) (by decide)) h126
  have h128 : InCover R (s+128) c128 := move edge127 (obs 127 (by decide) (by decide)) h127
  have h129 : InCover R (s+129) c129 := move edge128 (obs 128 (by decide) (by decide)) h128
  have h130 : InCover R (s+130) c130 := move edge129 (obs 129 (by decide) (by decide)) h129
  have h131 : InCover R (s+131) c131 := move edge130 (obs 130 (by decide) (by decide)) h130
  have h132 : InCover R (s+132) c132 := move edge131 (obs 131 (by decide) (by decide)) h131
  have h133 : InCover R (s+133) c133 := move edge132 (obs 132 (by decide) (by decide)) h132
  obtain ⟨p,hp,_⟩ := h133
  simp [c133] at hp
end Ruliology.CellularAutomata.Rule30SwapCoverRun
