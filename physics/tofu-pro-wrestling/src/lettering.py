from fontTools.ttLib import TTFont
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
font=TTFont('/usr/share/fonts/opentype/noto/NotoSansCJK-Bold.ttc',fontNumber=0)
glyphs=font.getGlyphSet()
def path(c,i):
 p=SVGPathPen(glyphs)
 glyphs[font.getBestCmap()[ord(c)]].draw(TransformPen(p,(.145,0,.034,-.151,46+141*i,188+abs(i-2.5)*5)))
 return '<path d="'+p.getCommands()+'"/>'
paths=[path(c,i) for i,c in enumerate('豆腐プロレス')]
print('''<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 960 270" stroke-linejoin="round">
<defs>
<linearGradient id="gold" x2="0" y2="1"><stop stop-color="#fffadc"/><stop offset=".2" stop-color="#ffed7b"/><stop offset=".48" stop-color="#ffcc24"/><stop offset=".51" stop-color="#ffae02"/><stop offset="1" stop-color="#ff7111"/></linearGradient>
<linearGradient id="white" x2=".1" y2="1"><stop stop-color="white"/><stop offset=".5" stop-color="white"/><stop offset=".52" stop-color="#c8e8ff"/><stop offset="1" stop-color="white"/></linearGradient>
<g id="a">'''+''.join(paths[:2])+'''</g><g id="b">'''+''.join(paths[2:])+'''</g>
<g id="all"><use xlink:href="#a"/><use xlink:href="#b"/></g></defs>
<g transform="rotate(-3 480 135)">
<path d="M17 207L96 87 20 115 101 44 908 79 952 46 901 136 952 127 861 227 525 223 462 257 402 231 5 240 69 194Z" fill="#eb2f26"/>
<path d="M2 217L83 110 50 120 125 60 847 112 934 76 839 214 44 234 58 211Z" fill="#151128"/>
<use xlink:href="#all" stroke="#090d20" stroke-width="27" transform="translate(0 14)"/>
<use xlink:href="#all" stroke="#fff19c" stroke-width="29"/>
<use xlink:href="#all" stroke="#100e22" stroke-width="24"/>
<use xlink:href="#all" stroke="#990f15" stroke-width="9" transform="translate(0 8)"/>
<use xlink:href="#a" stroke="url(#white)" fill="url(#white)" stroke-width="5"/>
<use xlink:href="#b" stroke="url(#gold)" fill="url(#gold)" stroke-width="6"/>
</g></svg>''')
